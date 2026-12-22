// A model built in memory, as a frontend builds it with manyan.h's IR, in
// place of a module's text and its configuration (docs/frontend.md). Each
// call of manyan_ir_NAME is a method NAME giving the node made, a number; a
// count and its arrays one array each: ir.define("Inv", [], ir.call("<",
// [x, ir.int(3)])). The calls are kept, and check makes them again in a
// Worker of its own, as run checks a module's text; a misuse makes the
// check fail with its first error.

import { compile, spawn } from "./thread.js";

// Each call's arguments past the builder, as Python's manyan.IR gives them:
// s a string (or null), i an int, I an int64, e a node (or 0), z a count,
// that of the array after it where one is given, N an array of nodes, S of
// strings; but path's steps one array, each a node or a string for a field.
export const CALLS = {
  module: "s", extends: "s", add: "ei", constant: "si", variable: "s", param: "si", define: "szNe",
  function_def: "szNe", recursive: "si", instance: "szNszSN", assume: "se", theorem: "se", bool: "i", int: "I",
  numeral: "s", string: "sz", name: "s", call: "szN", through: "eszN", op: "izN", lambda: "zNe", bounds: "zSie",
  bind: "izNe", let: "zNe", if: "eee", case: "zNNe", record: "zSN", record_set: "zSN", field: "es", path: "zNS",
  except: "ezNN", at: "", fairness: "iee", model_value: "s", model: "is", assign: "se", replace: "ss",
  locate: "iiii", locate_part: "eziiii", label: "szSe", assume_prove: "zNe", axiom: "se", nested: "s", end: "",
  assign_in: "sszNe", replace_in: "sss",
};

const names = (s) => Object.fromEntries(s.split(" ").map((n, i) => [n, i]));
const Op = names("AND OR NOT IMPLIES EQUIV EQ NEQ IN NOTIN CUP CAP SETMINUS SUBSETEQ SUBSET UNION DOMAIN PRIME " +
  "UNCHANGED ENABLED ALWAYS EVENTUALLY LEADSTO TIMES CDOT WHILE BOOLEAN STRING AND_LIST OR_LIST SET_ENUM TUPLE APPLY " +
  "FUNCTION_SET SQ_ACTION ANGLE_ACTION");
const Binder = names("FORALL EXISTS CHOOSE FILTER MAP FUNCTION TFORALL TEXISTS");
const Statement = names("INIT NEXT SPECIFICATION INVARIANT PROPERTY CONSTRAINT ACTION_CONSTRAINT SYMMETRY VIEW " +
  "ALIAS POSTCONDITION CHECK_DEADLOCK POSSIBLE PERIODIC RL_REWARD");

export class IR {
  /** The calls made: [name, args] each, the node of the i-th (from 1) i. */
  calls = [];

  constructor() {
    for (const name of Object.keys(CALLS)) this[name] = (...args) => this.calls.push([name, args]);
  }

  /**
   * Check the model built, with the command line `args` of run but for SPEC
   * and -config, which the IR gives. Resolves to the exit status, what it
   * printed, what it found (run's result), and its first error message and
   * where (module, line, col, endLine, endCol), or null for none.
   */
  async check(args = [], { signal } = {}) {
    const module = await compile();
    signal?.throwIfAborted();
    const worker = spawn(signal);
    try {
      const { first, ...r } = await worker.ask({ module, args, ir: this.calls });
      return { ...r, error: first };
    } finally {
      worker.terminate();
    }
  }
}

// manyan.h's ManyanOp, ManyanBinder and ManyanModel, by name: ir.EQ, ir.FORALL, ir.INIT.
Object.assign(IR.prototype, Op, Binder, Statement);
