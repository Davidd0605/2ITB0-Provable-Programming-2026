include "submission.dfy"

// does not verify until Flip and IndexOfMax have sensible specifications

module Test refines Submission {
  method Main()
  {
    var b := new int[] [5, 1, 4, 2, 3, 1];
    PancakeSort(b);
    assert sorted(b, 0, b.Length);
    print b[..], "\n";
  }

  method FlipTest() {
    var c := new int[] [5, 1, 4, 2, 3, 1];
    Flip(c, 2);
    assert c[..] == [4, 1, 5, 2, 3, 1];
  }

  method IndexOfMaxTest() {
    var d := new int[] [5, 1, 4, 2, 3, 1];
    var m := IndexOfMax(d, 3);
    assert d[0] > d[1];
    assert m == 0;

    var e := new int[][5, 1, 5];
    m := IndexOfMax(e, 3);
    assert e[0] > e[1];
    assert m == 0 || m == 2;
  }
}
