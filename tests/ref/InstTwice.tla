---- MODULE InstTwice ----
\* Two instances give G: SANY warns, and keeps the first.
VARIABLE x
INSTANCE TwiceA
INSTANCE TwiceB
Init == x = G
Next == x' = x
I2 == x = 2
I7 == x = 7
====
