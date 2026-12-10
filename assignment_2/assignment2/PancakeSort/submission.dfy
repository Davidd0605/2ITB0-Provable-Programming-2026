// Please, before you do anything else, add your names here:
// Group:    32
// Member 1: Constantinof Alexia: 2130793
// Member 2: Dediu David: 2096676

include "assignment.dfy"
 
module Submission refines Assignment {
  // reverses the first k+1 elements of a
  method Flip(a: array<int>, k: int)     
    modifies a
    requires 0 <= k < a.Length

    ensures multiset(a[..]) == multiset(old(a[..])) // maintains elements of array
    ensures forall i | 0 <= i <= k :: a[i] == old(a[k - i])
    ensures forall j | k < j < a.Length :: a[j] == old(a[j])
  {
  var i := 0;
  while i < k / 2 + 1
      invariant 0 <= i <= k / 2 + 1
      invariant multiset(a[..]) == multiset(old(a[..]))           // maintains elements of array

      invariant forall j | 0 <= j < i :: a[j] == old(a[k - j])    // first i are flipped
      invariant forall j | 0 <= j < i :: a[k - j] == old(a[j])    // last i are flipped
      invariant forall j | i <= j <= k - i :: a[j] == old(a[j])   // middle elements are the same

      invariant forall j | k < j < a.Length :: a[j] == old(a[j])  // everything else untouched
    {
      a[i], a[k - i] := a[k - i], a[i];   // swap around
      i := i + 1;
    }
  }

  // Index of a maximum of a[0..size).
  method IndexOfMax(a: array<int>, size: int) returns (m: int)
    requires 0 < size <= a.Length
    requires a.Length > 0
    requires size <= a.Length

    ensures 0 <= m < size
    ensures forall i | 0 <= i < size :: a[i] <= a[m]
  {
    var i := 0;
    m := i;
    
    while (i < size) 
      invariant 0 <= i <= size
      invariant 0 <= m < size
      invariant forall j | 0 <= j < i :: a[j] <= a[m]
    {
      if (a[i] > a[m]) {
        m := i;
      }
      i := i + 1;
    }
  }
  
  @TimeLimit(60)
  // TODO: add invariants, etc.AA
  method PancakeSort(a: array<int>)
    // postconditions copied from module Assignment
    //ensures sorted(a, 0, a.Length)
    //ensures multiset(a[..]) == multiset(old(a[..]))
  {
    var size := a.Length;
    while size > 1
      invariant 0 <= size <= a.Length

      invariant sorted(a, size, a.Length) // suffix is sorted
      invariant forall i, j | 0 <= i < size <= j < a.Length :: a[i] <= a[j] // everything in the prefix is smaller than everything in the suffix

      invariant multiset(a[..]) == multiset(old(a[..])) // array maintains the same elements
    {

      // from invariants:
      assert sorted(a, size, a.Length);
      assert forall i, j | 0 <= i < size <= j < a.Length :: a[i] <= a[j];

      var m := IndexOfMax(a, size); // m = max index of a[0..size)

      // from postconditions we know:
      assert  0 <= m < size;
      assert forall i | 0 <= i < size :: a[i] <= a[m];

      ghost var temp := a[m];
      assert forall i | 0 <= i < size :: a[i] <= temp; // temp is the biggest in the prefix
      Flip(a, m); // flip m + 1 elements, so the element on position m + 1 (a[m]) is now on position 0

      assert forall i | 0 <= i < size :: a[i] <= temp; // temp is still the biggest

      // from postcondition
      assert a[0] == temp; // max is now on position 0;
      // now we know that a[0] is the biggest
      assert forall i | 0 <= i < size :: a[i] <= a[0];

      Flip(a, size - 1); // flip size elements, so the element on position 0 (old a[m]) is now on position size (a[size - 1 ])

      assert temp == a[size - 1]; // max is now here
      // so similarly
      assert forall i | 0 <= i < size :: a[i] <= a[size - 1];

      // we also know from the invariants that 
      assert forall i | size <= i < a.Length:: a[size - 1] <= a[i];

      //therefore the suffix is still sorted since the element we are adding is the smallest and we just append it on the left
      size := size - 1;

      assert sorted(a, size, a.Length);
    }
    //do case distinction if needed;
    assert size in {0, 1};
  } 
}
