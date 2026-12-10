include "submission.dfy"

module Test refines Submission {
  // import opened Submission

  type T = int

  predicate lte(a: T, b: T)
  { a <= b }

  method Test1()
  {   
    var F := (i: int, j: int) => 3 * i + 5 * j;
    var key := 3 * 4 + 5 * 2;   // occurs at (4, 2)
    assert F(4, 2) == key;
    var m, n, steps := Search(F, 6, 7, key);
    assert (m, n) == (4, 2);
    print "F(", m, ", ", n, ") = ", F(m, n), "\n";
  }
}