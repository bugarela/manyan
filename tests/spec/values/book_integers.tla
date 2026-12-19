---- MODULE book_integers ----
\* options: -strict
\* semantics: an integer is unbounded, where TLC's are of 32 bits; Manyan's -strict ones are of 64, past which is TLC's overflow error
EXTENDS Integers, TLC
ASSUME PrintT(<<2147483647 + 2, -2147483647 - 5, 100000 * 100000, 2^40, -(-2147483648), 2147483648>>)
ASSUME PrintT(2^63)
====
