# tlasm: the TLA+ spec manager, version 1

tlasm declares which TLA+ modules a project takes from git repositories and
puts them in one directory that TLA+ tools can search. This document is the
standard. Any tool may implement it. Manyan is one client.

There is no registry. A package is a git repository, and its versions are
its tags.

## Files

A project has, in one directory, its root:

| file | written by | commit it |
|---|---|---|
| `tlasm.json` | you, or a client | yes |
| `tlasm.lock` | a client | yes |
| `tlasm_modules/` | a client | no |

Both files are UTF-8 JSON. A client finds the project of a directory or
file in the nearest directory at or above it that has a `tlasm.json`.

## The manifest: tlasm.json

```json
{
  "tlasm": 1,
  "name": "paxos",
  "version": "1.2.0",
  "modules": ["spec/Paxos.tla", "spec/Quorums.tla"],
  "dependencies": {
    "CommunityModules": {"git": "https://github.com/tlaplus/CommunityModules", "version": ">=202612160103"},
    "raft": {"git": "git@github.com:someone/raft-tla.git", "tag": "nightly"},
    "bits": {"git": "https://example.org/bits.git", "commit": "0123456789abcdef0123456789abcdef01234567",
             "modules": ["src/Bits.tla"]}
  },
  "models": [{"spec": "spec/MCPaxos.tla", "config": "spec/MCPaxos.cfg"}]
}
```

Only `tlasm` is required.

- `tlasm` is the version of this standard, the integer 1.
- `name` is the package's name. It matches `[A-Za-z0-9][A-Za-z0-9_.-]*`.
- `version` is the package's version, for people to read. The git tag, not
  this field, is what a client resolves.
- `modules` lists the files a user of the package gets. List every module
  the package's modules need that is neither a standard module nor a
  dependency's, helper modules too.
- `dependencies` maps a package name to where it comes from. A name must
  equal the `name` of the package's own manifest, if it has one.
- `models` lists the package's own tests: a root module and its
  configuration file. `config` defaults to the module's path with `.cfg`.
  It is information for people and tools. Version 1 gives it no command.

A path is relative to the package's root, uses `/`, has no empty, `.` or
`..` component, and names a regular file (not a symbolic link). A module
path ends in `.tla`, and the module's name, its file name without `.tla`,
matches `[A-Za-z0-9_]*[A-Za-z][A-Za-z0-9_]*`.

### A dependency

`git` is required, with exactly one of `version`, `tag` and `commit`.

- `git` is an `https://` or `ssh://` URL, or `user@host:path`. A `file://`
  URL is allowed in the root manifest, and in the manifest of a package
  that was itself fetched from a `file://` URL. A client refuses anything
  else, so a manifest cannot make git run a program.
- `version` is a version range.
- `tag` is the name of a git tag, taken exactly.
- `commit` is a commit's full hexadecimal object name.
- `modules`, optional, lists the files to take from the package, replacing
  what the package says.

### Which files a package gives

The first of:

1. `modules` in the dependency;
2. `modules` in the package's `tlasm.json`;
3. every `*.tla` file directly in the package's `modules/` directory, if it
   has one;
4. every `*.tla` file directly in the package's root.

A repository therefore needs no `tlasm.json` to be a package. If it has
neither a manifest nor any such file, that is an error.

### Versions and ranges

A tag is a version tag if it is one to three decimal numbers separated by
`.`, after an optional `v`: `v1.4.2`, `2.0`, `202612160103`. Missing numbers
are 0, and versions compare number by number. Other tags, pre-releases
such as `v2.0.0-rc1` among them, are reachable only through `tag`. If two
tags of a repository are the same version, the one that starts with `v`
is that version, and after that the first in byte order.

A range is one or more comparators separated by spaces, all of which must
hold:

| comparator | holds for |
|---|---|
| `1.4.2` | that version |
| `>=1.4.2`, `>1.4.2`, `<=2.0.0`, `<2.0.0` | as written |
| `^1.4.2` | `>=1.4.2 <2.0.0` |
| `^0.4.2` | `>=0.4.2 <0.5.0` |

A range must have a lower bound: a `^`, `>=` or exact comparator. `>` alone
does not give one.

## Resolution

A project gets at most one version of each package, because TLA+ module
names are global.

1. Start with the root manifest's dependencies as the requirements.
2. Take each requirement to a commit, once:
   - a range: the lowest version tag of its repository that satisfies it;
   - a tag: the commit the tag points to (an annotated tag is peeled);
   - a commit: itself.

   Read the manifest at that commit, if any, and add its dependencies to
   the requirements. Repeat until every requirement has been taken.
3. For each name, over all the requirements reached, including those of
   versions not selected:
   - all requirements must name the same source (see below);
   - if any requirement is a `tag` or a `commit`, all of those must be the
     same commit, which is selected, and it must have a version tag that
     satisfies every range, the requirement's tag if it is one;
   - otherwise the highest of the commits' versions is selected, and it
     must satisfy every range.
4. The selected commits are the project's packages. Their files must not
   include two modules of the same name.

A range is therefore a minimum: a sync never takes a newer version than
some manifest asks for, and the result does not depend on the order of the
requirements or on the day, as long as tags do not move. To upgrade a
dependency, raise its range.

Two URLs are the same source if they are equal after removing a trailing
`/` and `.git`, and writing `https://host/path`, `ssh://user@host/path` and
`user@host:path` as `host/path`.

A client reports a conflict with the name, and every requirement of that
name with who required it:

```
tlasm: conflicting requirements for seqs:
  the project requires version ^2.0.0 of https://example.org/seqs
  graphs 1.1.0 requires version ^1.0.0 of https://example.org/seqs
```

It also fails, naming the culprit, on a range no tag satisfies, a tag or
commit the repository does not have, two packages that give the same
module name, and a manifest it cannot read.

## The lock file: tlasm.lock

```json
{
  "tlasm": 1,
  "requires": {"seqs": {"git": "https://example.org/seqs", "version": "^1.0.0"}},
  "packages": {
    "seqs": {
      "git": "https://example.org/seqs",
      "commit": "0123456789abcdef0123456789abcdef01234567",
      "tag": "v1.0.0",
      "files": ["modules/A.tla", "modules/B.tla"],
      "hash": "sha256:038895c4e99cbe51dda51b326dc7b0177d35e2f62b776b0f60601c9afa04a1f1"
    }
  }
}
```

`requires` is a copy of the root manifest's `dependencies` as they were when
the lock was written. `packages` has one entry per package: its source, the
commit, the tag if one was used, the module files as paths in its
repository, and the hash of those files.

### The hash

Take each file's bytes as git stores them (`git cat-file blob
COMMIT:PATH`), not as a checkout writes them, which may change line
endings. For each file, in the byte order of the file names without
directories, write one line: the SHA-256 of its bytes in lowercase
hexadecimal, two spaces, the file name, a newline. The hash is `sha256:`
and the SHA-256 of those lines. It is what
`sha256sum A.tla B.tla | sha256sum` prints for `tlasm_modules`.

The hash above is that of two files, `A.tla` holding
`---- MODULE A ----`, newline, `====`, newline, and `B.tla` likewise.

## Sync

A sync makes `tlasm_modules/` hold the lock's files and nothing else
ending in `.tla`.

1. If `requires` differs from the manifest's `dependencies`, or there is no
   lock, resolve. A tag that the old lock had at another commit, from the
   same source, is an error: a tag moved.
2. Before changing anything, check `tlasm_modules/` against the old lock.
   Each of its packages' files must be all there with the lock's hash, or
   all absent. There must be no other `.tla` file. Otherwise the client
   fails and names the package or file: someone edited it. Deleting
   `tlasm_modules/` and syncing restores it.
3. Fetch each commit, check the fetched files against the lock's hash, and
   only when all match, write `tlasm_modules/` and the lock. A failed sync
   changes nothing.

A sync whose lock is current and whose directory matches it needs no
network.

## The directory

`tlasm_modules/` holds every package's module files, side by side, each
under its file name. A tool finds module `M` as `tlasm_modules/M.tla`.

A client that checks a module looks for a module it names in this order:
beside the module, then in the library directories the user gives it, then
in `tlasm_modules/` of the module's project, then among its standard
modules.

Tools that know nothing of tlasm take the directory as a library path:

| tool | how |
|---|---|
| TLC, SANY | `java -DTLA-Library=tlasm_modules -cp tla2tools.jar tlc2.TLC Spec` |
| Manyan | finds it itself; `-DTLA-Library=` also works |
| TLAPS | `tlapm -I tlasm_modules Spec.tla` |
| TLA+ Toolbox | File > Preferences > TLA+ Preferences > TLA+ library path locations |
| VS Code TLA+ extension | the `tlaplus.moduleSearchPaths` setting |

## CommunityModules

[CommunityModules](https://github.com/tlaplus/CommunityModules) is a tlasm
package as it is. Its modules are in `modules/`, and its release tags, like
`202612160103`, are versions:

```json
"CommunityModules": {"git": "https://github.com/tlaplus/CommunityModules", "version": ">=202612160103"}
```

Its releases promise no compatibility, so a range is `>=` and not `^`.

A tlasm package is TLA+ source. Some CommunityModules operators are
overridden in Java, and TLC uses the overrides only with
`CommunityModules-deps.jar` on its class path. Manyan computes most of them
itself ([std.md](std.md#communitymodules) lists which). The modules ending
in `Theorems` and `_proofs` extend modules of the TLAPS library, which must
be on the search path to load them.

Jars remain the way to ship Java overrides. tlasm does not fetch or build
them.

## Versioning of this standard

`tlasm` in both files is an integer. A client refuses a file whose number is
greater than it knows. It ignores fields it does not know, and keeps them
when it rewrites a manifest. A change that an older client would get wrong
by ignoring it raises the number.
