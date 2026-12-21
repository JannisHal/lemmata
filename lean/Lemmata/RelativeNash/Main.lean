module

public import Lemmata.RelativeNash.Statement

/-!
# The Complexity of Relative Approximate Nash Equilibria: the results

Each theorem proves the proposition of the same name in `Statement.lean`.
-/

@[expose] public section

namespace Lemmata.RelativeNash

open Multi MonitorGame

-- DOCS_BEGIN_MAIN
theorem two_player_upper : TwoPlayerUpper := fun hA hB hε hε1 hI hJ hk hlog =>
  sharp_relative_support hA hB hε hε1 hI hJ hk hlog

theorem two_player_lower : TwoPlayerLower := fun hn hε hδ hr hr' =>
  sharp_hybrid_lower hn hε hδ hr hr'

theorem multi_upper : MultiUpper := fun hA hk hε hε1 hn hK hlog =>
  multi_relative_support hA hk hε hε1 hn hK hlog

theorem multi_lower : MultiLower := fun hs hn hε hεC =>
  multi_relative_lower hs hn hε hεC

theorem list_length : ListLength := fun hA hk hn hε0 hε1 hT0 hT =>
  empirical_ane_length hA hk hn hε0 hε1 hT0 hT

theorem reservation : Reservation := fun hA hb ht ht' =>
  Multi.reserve hA hb ht ht'
-- DOCS_END_MAIN

end Lemmata.RelativeNash
