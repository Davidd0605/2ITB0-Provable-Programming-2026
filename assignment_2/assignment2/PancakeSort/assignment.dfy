module Predef {
    // No contents for this question
}

abstract module Assignment refines Predef {
  // a[lo..hi) is sorted in ascending order
  ghost predicate sorted(a: array<int>, lo: int, hi: int)
    reads a
  {
    forall p, q :: 0 <= lo <= p < q < hi <= a.Length ==> a[p] <= a[q]
  }

  method PancakeSort(a: array<int>)
    modifies a
    ensures sorted(a, 0, a.Length)
    ensures multiset(a[..]) == multiset(old(a[..]))
    
} 