\* covers: R63
---- MODULE R63_each ----
I == INSTANCE R63_each_A WITH N <- 1
J == INSTANCE R63_each_A WITH N <- "a"
P == I!Q = 1 /\ J!Q = "a"
====
