module

meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size2Mask00001
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P005
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P012
public import ENReplay.Keys.P022

@[expose] public section

/- ENReplay.Batches.Degree.B0040 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows02560

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01403 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2819417) 67108864, degreeTerms% "01403 1;01408 -1;04115 -1;04359 -1;05629 -1;06753 -1;05643 -1;06759 -1;08437 -1;09297 -1;07239 -1;07774 -1;09973 -1;10613 -1;09980 -1;10620 -1;11064 -1;11466 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01408 P002.0708;04115 P002.0711;04359 P002.0712;05629 P002.0713;06753 P002.0714;05643 P002.0715;06759 P002.0716;08437 P002.0717;09297 P002.0718;07239 P002.0719;07774 P002.0720;09973 P002.0721;10613 P002.0722;09980 P002.0723;10620 P002.0724;11064 P002.0725;11466 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01403 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3368815) 33554432, degreeTerms% "01403 1;01407 -1;04243 -1;04359 -1;06311 -1;06753 -1;06325 -1;06759 -1;09141 -1;09297 -1;07587 -1;07774 -1;10332 -1;10613 -1;10339 -1;10620 -1;11241 -1;11466 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01407 P002.0708;04243 P002.0760;04359 P002.0712;06311 P002.0728;06753 P002.0714;06325 P002.0729;06759 P002.0716;09141 P002.0730;09297 P002.0718;07587 P002.0731;07774 P002.0720;10332 P002.0732;10613 P002.0722;10339 P002.0748;10620 P002.0724;11241 P002.0734;11466 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01403 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1652163) 67108864, degreeTerms% "01403 1;01406 -1;05035 -1;05629 -1;06311 -1;06753 -1;07466 -1;08437 -1;09141 -1;09297 -1;09773 -1;09973 -1;10332 -1;10613 -1;10970 -1;11064 -1;11241 -1;11466 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01406 P002.0708;05035 P002.0751;05629 P002.0713;06311 P002.0728;06753 P002.0714;07466 P002.0736;08437 P002.0717;09141 P002.0730;09297 P002.0718;09773 P002.0737;09973 P002.0721;10332 P002.0732;10613 P002.0722;10970 P002.0738;11064 P002.0725;11241 P002.0734;11466 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01403 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1831017) 67108864, degreeTerms% "01403 1;01405 -1;05061 -1;05643 -1;06325 -1;06759 -1;07466 -1;08437 -1;09141 -1;09297 -1;09780 -1;09980 -1;10339 -1;10620 -1;10970 -1;11064 -1;11241 -1;11466 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01405 P002.0708;05061 P002.0739;05643 P002.0715;06325 P002.0729;06759 P002.0716;07466 P002.0736;08437 P002.0717;09141 P002.0730;09297 P002.0718;09780 P002.0750;09980 P002.0723;10339 P002.0748;10620 P002.0724;10970 P002.0738;11064 P002.0725;11241 P002.0734;11466 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01403 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-18927909) 67108864, degreeTerms% "01403 1;01404 -1;07030 -1;07239 -1;07587 -1;07774 -1;09773 -1;09973 -1;10332 -1;10613 -1;09780 -1;09980 -1;10339 -1;10620 -1;10970 -1;11064 -1;11241 -1;11466 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01404 P002.0708;07030 P002.0741;07239 P002.0719;07587 P002.0731;07774 P002.0720;09773 P002.0737;09973 P002.0721;10332 P002.0732;10613 P002.0722;09780 P002.0750;09980 P002.0723;10339 P002.0748;10620 P002.0724;10970 P002.0738;11064 P002.0725;11241 P002.0734;11466 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04109 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-559636232588699190337115915366005) 5111167220120220946834707324076032, degreeTerms% "04109 1;04115 -1;15998 -1;16072 -1;16367 -1;16631 -1;16369 -1;16632 -1;17713 -1;17885 -1;16819 -1;17177 -1;18326 -1;18768 -1;18327 -1;18769 -1;19245 -1;19783 -1;16828 -1;17188 -1;18331 -1;18774 -1;18332 -1;18775 -1;19249 -1;19788 -1;19919 -1;19970 -1;20262 -1;20532 -1;20263 -1;20533 -1;20687 -1;20754 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04115 P002.0711;15998 P005.1691;16072 P005.1692;16367 P005.1693;16631 P005.1694;16369 P005.1695;16632 P005.1696;17713 P005.1697;17885 P005.1698;16819 P005.1699;17177 P005.1700;18326 P005.1701;18768 P005.1702;18327 P005.1703;18769 P005.1704;19245 P005.1705;19783 P005.1706;16828 P005.1707;17188 P005.1708;18331 P005.1709;18774 P005.1710;18332 P005.1711;18775 P005.1712;19249 P005.1713;19788 P005.1714;19919 P005.1715;19970 P005.1716;20262 P005.1717;20532 P005.1718;20263 P005.1719;20533 P005.1720;20687 P005.1721;20754 P005.1722"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04109 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (747813260526801538596647141352301) 5111167220120220946834707324076032, degreeTerms% "04109 1;04114 -1;16040 -1;16072 -1;16565 -1;16631 -1;16567 -1;16632 -1;17860 -1;17885 -1;17115 -1;17177 -1;18719 -1;18768 -1;18720 -1;18769 -1;19741 -1;19783 -1;17126 -1;17188 -1;18725 -1;18774 -1;18726 -1;18775 -1;19746 -1;19788 -1;19944 -1;19970 -1;20484 -1;20532 -1;20485 -1;20533 -1;20717 -1;20754 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04114 P002.0711;16040 P005.1723;16072 P005.1692;16565 P005.1724;16631 P005.1694;16567 P005.1725;16632 P005.1696;17860 P005.1726;17885 P005.1698;17115 P005.1727;17177 P005.1700;18719 P005.1728;18768 P005.1702;18720 P005.1759;18769 P005.1704;19741 P005.1730;19783 P005.1706;17126 P005.1731;17188 P005.1708;18725 P005.1732;18774 P005.1710;18726 P005.1767;18775 P005.1712;19746 P005.1734;19788 P005.1714;19944 P005.1760;19970 P005.1716;20484 P005.1736;20532 P005.1718;20485 P005.1737;20533 P005.1720;20717 P005.1738;20754 P005.1722"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04109 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2411249445221223008383661875679755) 15333501660360662840504121972228096, degreeTerms% "04109 1;04113 -1;16273 -1;16367 -1;16565 -1;16631 -1;17674 -1;17713 -1;17860 -1;17885 -1;18285 -1;18326 -1;18719 -1;18768 -1;19211 -1;19245 -1;19741 -1;19783 -1;18290 -1;18331 -1;18725 -1;18774 -1;19215 -1;19249 -1;19746 -1;19788 -1;20223 -1;20262 -1;20484 -1;20532 -1;20668 -1;20687 -1;20717 -1;20754 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04113 P002.0711;16273 P005.1739;16367 P005.1693;16565 P005.1724;16631 P005.1694;17674 P005.1740;17713 P005.1697;17860 P005.1726;17885 P005.1698;18285 P005.1741;18326 P005.1701;18719 P005.1728;18768 P005.1702;19211 P005.1742;19245 P005.1705;19741 P005.1730;19783 P005.1706;18290 P005.1743;18331 P005.1709;18725 P005.1732;18774 P005.1710;19215 P005.1744;19249 P005.1713;19746 P005.1734;19788 P005.1714;20223 P005.1745;20262 P005.1717;20484 P005.1736;20532 P005.1718;20668 P005.1746;20687 P005.1721;20717 P005.1738;20754 P005.1722"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04109 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-8083497) 67108864, degreeTerms% "04109 1;04112 -1;16275 -1;16369 -1;16567 -1;16632 -1;17674 -1;17713 -1;17860 -1;17885 -1;18286 -1;18327 -1;18720 -1;18769 -1;19211 -1;19245 -1;19741 -1;19783 -1;18291 -1;18332 -1;18726 -1;18775 -1;19215 -1;19249 -1;19746 -1;19788 -1;20224 -1;20263 -1;20485 -1;20533 -1;20668 -1;20687 -1;20717 -1;20754 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04112 P002.0711;16275 P005.1747;16369 P005.1695;16567 P005.1725;16632 P005.1696;17674 P005.1740;17713 P005.1697;17860 P005.1726;17885 P005.1698;18286 P005.1761;18327 P005.1703;18720 P005.1759;18769 P005.1704;19211 P005.1742;19245 P005.1705;19741 P005.1730;19783 P005.1706;18291 P005.1768;18332 P005.1711;18726 P005.1767;18775 P005.1712;19215 P005.1744;19249 P005.1713;19746 P005.1734;19788 P005.1714;20224 P005.1750;20263 P005.1719;20485 P005.1737;20533 P005.1720;20668 P005.1746;20687 P005.1721;20717 P005.1738;20754 P005.1722"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.DegreeTransfer.Extensions.x4_126_3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04109 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1162133) 67108864, degreeTerms% "04109 1;04111 -1;16776 -1;16819 -1;17115 -1;17177 -1;18285 -1;18326 -1;18719 -1;18768 -1;18286 -1;18327 -1;18720 -1;18769 -1;19211 -1;19245 -1;19741 -1;19783 -1;19898 -1;19919 -1;19944 -1;19970 -1;20223 -1;20262 -1;20484 -1;20532 -1;20224 -1;20263 -1;20485 -1;20533 -1;20668 -1;20687 -1;20717 -1;20754 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04111 P002.0711;16776 P005.1752;16819 P005.1699;17115 P005.1727;17177 P005.1700;18285 P005.1741;18326 P005.1701;18719 P005.1728;18768 P005.1702;18286 P005.1761;18327 P005.1703;18720 P005.1759;18769 P005.1704;19211 P005.1742;19245 P005.1705;19741 P005.1730;19783 P005.1706;19898 P005.1762;19919 P005.1715;19944 P005.1760;19970 P005.1716;20223 P005.1745;20262 P005.1717;20484 P005.1736;20532 P005.1718;20224 P005.1750;20263 P005.1719;20485 P005.1737;20533 P005.1720;20668 P005.1746;20687 P005.1721;20717 P005.1738;20754 P005.1722"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04109 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (8506545) 67108864, degreeTerms% "04109 1;04110 -1;16785 -1;16828 -1;17126 -1;17188 -1;18290 -1;18331 -1;18725 -1;18774 -1;18291 -1;18332 -1;18726 -1;18775 -1;19215 -1;19249 -1;19746 -1;19788 -1;19898 -1;19919 -1;19944 -1;19970 -1;20223 -1;20262 -1;20484 -1;20532 -1;20224 -1;20263 -1;20485 -1;20533 -1;20668 -1;20687 -1;20717 -1;20754 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04110 P002.0711;16785 P005.1763;16828 P005.1707;17126 P005.1731;17188 P005.1708;18290 P005.1743;18331 P005.1709;18725 P005.1732;18774 P005.1710;18291 P005.1768;18332 P005.1711;18726 P005.1767;18775 P005.1712;19215 P005.1744;19249 P005.1713;19746 P005.1734;19788 P005.1714;19898 P005.1762;19919 P005.1715;19944 P005.1760;19970 P005.1716;20223 P005.1745;20262 P005.1717;20484 P005.1736;20532 P005.1718;20224 P005.1750;20263 P005.1719;20485 P005.1737;20533 P005.1720;20668 P005.1746;20687 P005.1721;20717 P005.1738;20754 P005.1722"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.DegreeTransfer.Extensions.x4_126_5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00472 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-94947) 4194304, degreeTerms% "00472 1;00473 -1;01429 -1;01704 -1;02634 -1;03103 -1;02783 -1;03228 -1;03223 -1;03605 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00473 P002.0695;01429 P002.0704;02634 P002.0705;02783 P002.0706;03223 P002.0761;01704 P002.0700;03103 P002.0701;03228 P002.0702;03605 P002.0703"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00472 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3206549) 67108864, degreeTerms% "00472 1;00476 -1;01286 -1;01704 -1;02557 -1;03103 -1;02629 -1;03228 -1;03091 -1;03605 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00476 P002.0695;01286 P002.0696;02557 P002.0697;02629 P002.0698;03091 P002.0699;01704 P002.0700;03103 P002.0701;03228 P002.0702;03605 P002.0703"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00472 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-91431) 16777216, degreeTerms% "00472 1;00485 -1;01277 -1;02634 -1;02557 -1;03103 -1;01696 -1;03223 -1;03091 -1;03605 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00485 P002.0762;01277 P002.0708;01696 P002.0763;02557 P002.0697;03091 P002.0699;02634 P002.0705;03223 P002.0761;03103 P002.0701;03605 P002.0703"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00472 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-602659) 33554432, degreeTerms% "00472 1;00481 -1;01414 -1;02783 -1;02629 -1;03228 -1;01696 -1;03223 -1;03091 -1;03605 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00481 P002.0695;01414 P002.0710;01696 P002.0763;02629 P002.0698;03091 P002.0699;02783 P002.0706;03223 P002.0761;03228 P002.0702;03605 P002.0703"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01424 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1488149) 67108864, degreeTerms% "01424 1;01429 -1;04121 -1;04365 -1;05650 -1;06772 -1;05685 -1;06798 -1;08471 -1;09351 -1;07280 -1;07847 -1;10036 -1;10711 -1;10050 -1;10725 -1;11070 -1;11473 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01429 P002.0708;04121 P002.0711;04365 P002.0712;05650 P002.0713;06772 P002.0714;05685 P002.0715;06798 P002.0716;08471 P002.0717;09351 P002.0718;07280 P002.0719;07847 P002.0720;10036 P002.0721;10711 P002.0722;10050 P002.0723;10725 P002.0724;11070 P005.1769;11473 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02560
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02576

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01424 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2710775) 67108864, degreeTerms% "01424 1;01428 -1;04214 -1;04365 -1;06339 -1;06772 -1;06388 -1;06798 -1;09160 -1;09351 -1;07599 -1;07847 -1;10379 -1;10711 -1;10405 -1;10725 -1;11248 -1;11473 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01428 P002.0708;04214 P002.0760;04365 P002.0712;06339 P002.0728;06772 P002.0714;06388 P002.0729;06798 P002.0716;09160 P002.0730;09351 P002.0718;07599 P002.0764;07847 P002.0720;10379 P002.0732;10711 P002.0722;10405 P002.0748;10725 P002.0724;11248 P002.0734;11473 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01424 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-110165) 16777216, degreeTerms% "01424 1;01427 -1;05017 -1;05650 -1;06339 -1;06772 -1;07442 -1;08471 -1;09160 -1;09351 -1;09761 -1;10036 -1;10379 -1;10711 -1;10958 -1;11070 -1;11248 -1;11473 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01427 P002.0708;05017 P002.0751;05650 P002.0713;06339 P002.0728;06772 P002.0714;07442 P002.0736;08471 P002.0717;09160 P002.0730;09351 P002.0718;09761 P002.0737;10036 P002.0721;10379 P002.0732;10711 P002.0722;10958 P005.1770;11070 P005.1769;11248 P002.0734;11473 P002.0726"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01424 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-190359) 16777216, degreeTerms% "01424 1;01426 -1;05065 -1;05685 -1;06388 -1;06798 -1;07442 -1;08471 -1;09160 -1;09351 -1;09795 -1;10050 -1;10405 -1;10725 -1;10958 -1;11070 -1;11248 -1;11473 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01426 P002.0708;05065 P005.1766;05685 P002.0715;06388 P002.0729;06798 P002.0716;07442 P002.0736;08471 P002.0717;09160 P002.0730;09351 P002.0718;09795 P002.0765;10050 P002.0723;10405 P002.0748;10725 P002.0724;10958 P005.1770;11070 P005.1769;11248 P002.0734;11473 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01424 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2529709) 67108864, degreeTerms% "01424 1;01425 -1;07077 -1;07280 -1;07599 -1;07847 -1;09761 -1;10036 -1;10379 -1;10711 -1;09795 -1;10050 -1;10405 -1;10725 -1;10958 -1;11070 -1;11248 -1;11473 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01425 P002.0708;07077 P002.0741;07280 P002.0719;07599 P002.0764;07847 P002.0720;09761 P002.0737;10036 P002.0721;10379 P002.0732;10711 P002.0722;09795 P002.0765;10050 P002.0723;10405 P002.0748;10725 P002.0724;10958 P005.1770;11070 P005.1769;11248 P002.0734;11473 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04116 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3230851720862695222983033915491) 20282409603651670423947251286016, degreeTerms% "04116 1;04121 -1;15999 -1;16073 -1;16370 -1;16634 -1;16375 -1;16638 -1;17718 -1;17893 -1;16830 -2;17193 -2;18340 -2;18788 -2;18342 -2;18790 -2;19257 -2;19800 -2;19923 -1;19977 -1;20272 -1;20547 -1;20274 -1;20549 -1;20688 -1;20755 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04121 P002.0711;15999 P005.1691;16073 P005.1692;16370 P005.1693;16634 P005.1694;16375 P005.1695;16638 P005.1696;17718 P005.1697;17893 P005.1698;16830 P005.1699;17193 P005.1700;18340 P005.1701;18788 P005.1702;18342 P005.1703;18790 P005.1704;19257 P005.1705;19800 P005.1706;16830 P005.1707;17193 P005.1708;18340 P005.1709;18788 P005.1710;18342 P005.1711;18790 P005.1712;19257 P005.1713;19800 P005.1714;19923 P005.1715;19977 P005.1716;20272 P005.1717;20547 P005.1718;20274 P005.1719;20549 P005.1720;20688 P005.1721;20755 P005.1722"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04116 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-350227) 16777216, degreeTerms% "04116 1;04120 -1;16042 -1;16073 -1;16569 -1;16634 -1;16576 -1;16638 -1;17863 -1;17893 -1;17131 -2;17193 -2;18730 -2;18788 -2;18734 -2;18790 -2;19758 -2;19800 -2;19949 -1;19977 -1;20499 -1;20547 -1;20501 -1;20549 -1;20718 -1;20755 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04120 P002.0711;16042 P005.1723;16073 P005.1692;16569 P005.1724;16634 P005.1694;16576 P005.1725;16638 P005.1696;17863 P005.1726;17893 P005.1698;17131 P005.1727;17193 P005.1700;18730 P005.1728;18788 P005.1702;18734 P005.1759;18790 P005.1704;19758 P005.1730;19800 P005.1706;17131 P005.1731;17193 P005.1708;18730 P005.1732;18788 P005.1710;18734 P005.1767;18790 P005.1712;19758 P005.1734;19800 P005.1714;19949 P005.1760;19977 P005.1716;20499 P005.1736;20547 P005.1718;20501 P005.1737;20549 P005.1720;20718 P005.1738;20755 P005.1722"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04116 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-780985657446971615434631101795) 20282409603651670423947251286016, degreeTerms% "04116 1;04119 -1;16276 -1;16370 -1;16569 -1;16634 -1;17675 -1;17718 -1;17863 -1;17893 -1;18292 -2;18340 -2;18730 -2;18788 -2;19223 -2;19257 -2;19758 -2;19800 -2;20233 -1;20272 -1;20499 -1;20547 -1;20669 -1;20688 -1;20718 -1;20755 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04119 P002.0711;16276 P005.1739;16370 P005.1693;16569 P005.1724;16634 P005.1694;17675 P005.1740;17718 P005.1697;17863 P005.1726;17893 P005.1698;18292 P005.1741;18340 P005.1701;18730 P005.1728;18788 P005.1702;19223 P005.1742;19257 P005.1705;19758 P005.1730;19800 P005.1706;18292 P005.1743;18340 P005.1709;18730 P005.1732;18788 P005.1710;19223 P005.1744;19257 P005.1713;19758 P005.1734;19800 P005.1714;20233 P005.1745;20272 P005.1717;20499 P005.1736;20547 P005.1718;20669 P005.1746;20688 P005.1721;20718 P005.1738;20755 P005.1722"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04116 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4696177) 67108864, degreeTerms% "04116 1;04118 -1;16281 -1;16375 -1;16576 -1;16638 -1;17675 -1;17718 -1;17863 -1;17893 -1;18296 -2;18342 -2;18734 -2;18790 -2;19223 -2;19257 -2;19758 -2;19800 -2;20235 -1;20274 -1;20501 -1;20549 -1;20669 -1;20688 -1;20718 -1;20755 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04118 P002.0711;16281 P005.1747;16375 P005.1695;16576 P005.1725;16638 P005.1696;17675 P005.1740;17718 P005.1697;17863 P005.1726;17893 P005.1698;18296 P005.1761;18342 P005.1703;18734 P005.1759;18790 P005.1704;19223 P005.1742;19257 P005.1705;19758 P005.1730;19800 P005.1706;18296 P005.1768;18342 P005.1711;18734 P005.1767;18790 P005.1712;19223 P005.1744;19257 P005.1713;19758 P005.1734;19800 P005.1714;20235 P005.1750;20274 P005.1719;20501 P005.1737;20549 P005.1720;20669 P005.1746;20688 P005.1721;20718 P005.1738;20755 P005.1722"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.DegreeTransfer.Extensions.x4_126_3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04116 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (4931579) 67108864, degreeTerms% "04116 1;04117 -1;16787 -1;16830 -1;17131 -1;17193 -1;18292 -1;18340 -1;18730 -1;18788 -1;18296 -1;18342 -1;18734 -1;18790 -1;19223 -1;19257 -1;19758 -1;19800 -1;19901 -1;19923 -1;19949 -1;19977 -1;20233 -1;20272 -1;20499 -1;20547 -1;20235 -1;20274 -1;20501 -1;20549 -1;20669 -1;20688 -1;20718 -1;20755 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04117 P005.1751;16787 P005.1752;16830 P005.1699;17131 P005.1727;17193 P005.1700;18292 P005.1741;18340 P005.1701;18730 P005.1728;18788 P005.1702;18296 P005.1761;18342 P005.1703;18734 P005.1759;18790 P005.1704;19223 P005.1742;19257 P005.1705;19758 P005.1730;19800 P005.1706;19901 P005.1762;19923 P005.1715;19949 P005.1760;19977 P005.1716;20233 P005.1745;20272 P005.1717;20499 P005.1736;20547 P005.1718;20235 P005.1750;20274 P005.1719;20501 P005.1737;20549 P005.1720;20669 P005.1746;20688 P005.1721;20718 P005.1738;20755 P005.1722"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (4931579) 67108864, degreeTerms% "04116 1;04117 -1;16787 -1;16830 -1;17131 -1;17193 -1;18292 -1;18340 -1;18730 -1;18788 -1;18296 -1;18342 -1;18734 -1;18790 -1;19223 -1;19257 -1;19758 -1;19800 -1;19901 -1;19923 -1;19949 -1;19977 -1;20233 -1;20272 -1;20499 -1;20547 -1;20235 -1;20274 -1;20501 -1;20549 -1;20669 -1;20688 -1;20718 -1;20755 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00499 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-5218591) 67108864, degreeTerms% "00499 1;00501 -1;01445 -1;01720 -1;02710 -2;03140 -2;03239 -1;03622 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00501 P002.0695;01445 P002.0710;01720 P002.0709;02710 P002.0698;03140 P002.0699;02710 P002.0742;03140 P002.0707;03239 P002.0766;03622 P002.0703"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00499 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1760405) 33554432, degreeTerms% "00499 1;00508 -1;01303 -1;01720 -1;02574 -2;03140 -2;03149 -1;03622 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00508 P002.0695;01303 P002.0708;01720 P002.0709;02574 P002.0697;03140 P002.0699;02574 P002.0705;03140 P002.0707;03149 P002.0701;03622 P002.0703"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00499 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-498769) 67108864, degreeTerms% "00499 1;00500 -1;01335 -1;02710 -1;02574 -1;03140 -1;01728 -1;03239 -1;03149 -1;03622 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00500 P002.0743;01335 P002.0696;02574 P002.0697;02710 P002.0698;03140 P002.0699;01728 P002.0767;03149 P002.0701;03239 P002.0766;03622 P002.0703"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-498769) 67108864, degreeTerms% "00499 1;00500 -1;01335 -1;02710 -1;02574 -1;03140 -1;01728 -1;03239 -1;03149 -1;03622 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01441 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1721181) 33554432, degreeTerms% "01441 1;01445 -1;04126 -1;04371 -1;05664 -2;06785 -2;08477 -1;09357 -1;07285 -1;07853 -1;10043 -2;10718 -2;11075 -1;11479 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01445 P002.0708;04126 P002.0711;04371 P002.0712;05664 P002.0713;06785 P002.0714;05664 P002.0715;06785 P002.0716;08477 P002.0717;09357 P002.0718;07285 P002.0719;07853 P002.0720;10043 P002.0721;10718 P002.0722;10043 P002.0723;10718 P002.0724;11075 P005.1769;11479 P002.0726"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01441 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (697487) 67108864, degreeTerms% "01441 1;01444 -1;04220 -1;04371 -1;06353 -2;06785 -2;09166 -1;09357 -1;07605 -1;07853 -1;10386 -2;10718 -2;11254 -1;11479 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01444 P002.0708;04220 P002.0760;04371 P002.0712;06353 P002.0728;06785 P002.0714;06353 P002.0729;06785 P002.0716;09166 P002.0730;09357 P002.0718;07605 P002.0764;07853 P002.0720;10386 P002.0732;10718 P002.0722;10386 P002.0748;10718 P002.0724;11254 P002.0734;11479 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02592

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01441 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (809743) 67108864, degreeTerms% "01441 1;01443 -1;05042 -1;05664 -1;06353 -1;06785 -1;07455 -1;08477 -1;09166 -1;09357 -1;09788 -1;10043 -1;10386 -1;10718 -1;10964 -1;11075 -1;11254 -1;11479 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01443 P002.0745;05042 P002.0751;05664 P002.0713;06353 P002.0728;06785 P002.0714;07455 P002.0736;08477 P002.0717;09166 P002.0730;09357 P002.0718;09788 P002.0737;10043 P002.0721;10386 P002.0732;10718 P002.0722;10964 P005.1770;11075 P005.1769;11254 P002.0734;11479 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (809743) 67108864, degreeTerms% "01441 1;01443 -1;05042 -1;05664 -1;06353 -1;06785 -1;07455 -1;08477 -1;09166 -1;09357 -1;09788 -1;10043 -1;10386 -1;10718 -1;10964 -1;11075 -1;11254 -1;11479 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01441 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5430639) 67108864, degreeTerms% "01441 1;01442 -1;07083 -1;07285 -1;07605 -1;07853 -1;09788 -2;10043 -2;10386 -2;10718 -2;10964 -1;11075 -1;11254 -1;11479 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01442 P002.0708;07083 P002.0741;07285 P002.0719;07605 P002.0764;07853 P002.0720;09788 P002.0737;10043 P002.0721;10386 P002.0732;10718 P002.0722;09788 P002.0759;10043 P002.0723;10386 P002.0748;10718 P002.0724;10964 P005.1770;11075 P005.1769;11254 P002.0734;11479 P002.0726"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04122 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1638693057539740945469371662585) 20282409603651670423947251286016, degreeTerms% "04122 1;04126 -1;16000 -1;16074 -1;16372 -2;16636 -2;17719 -1;17894 -1;16831 -2;17194 -2;18341 -4;18789 -4;19258 -2;19801 -2;19924 -1;19978 -1;20273 -2;20548 -2;20689 -1;20756 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04126 P002.0711;16000 P005.1691;16074 P005.1692;16372 P005.1693;16636 P005.1694;16372 P005.1695;16636 P005.1696;17719 P005.1697;17894 P005.1698;16831 P005.1699;17194 P005.1700;18341 P005.1701;18789 P005.1702;18341 P005.1703;18789 P005.1704;19258 P005.1705;19801 P005.1706;16831 P005.1707;17194 P005.1708;18341 P005.1709;18789 P005.1710;18341 P005.1711;18789 P005.1712;19258 P005.1713;19801 P005.1714;19924 P005.1715;19978 P005.1716;20273 P005.1717;20548 P005.1718;20273 P005.1719;20548 P005.1720;20689 P005.1721;20756 P005.1722"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04122 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-406642564437763137076691027210045599) 6928187166872959493434445777785061376, degreeTerms% "04122 1;04125 -1;16043 -1;16074 -1;16571 -2;16636 -2;17864 -1;17894 -1;17132 -2;17194 -2;18731 -4;18789 -4;19759 -2;19801 -2;19950 -1;19978 -1;20500 -2;20548 -2;20719 -1;20756 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04125 P002.0711;16043 P005.1723;16074 P005.1692;16571 P005.1724;16636 P005.1694;16571 P005.1725;16636 P005.1696;17864 P005.1726;17894 P005.1698;17132 P005.1727;17194 P005.1700;18731 P005.1728;18789 P005.1702;18731 P005.1759;18789 P005.1704;19759 P005.1730;19801 P005.1706;17132 P005.1731;17194 P005.1708;18731 P005.1732;18789 P005.1710;18731 P005.1767;18789 P005.1712;19759 P005.1734;19801 P005.1714;19950 P005.1760;19978 P005.1716;20500 P005.1736;20548 P005.1718;20500 P005.1737;20548 P005.1720;20719 P005.1738;20756 P005.1722"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04122 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-293757) 33554432, degreeTerms% "04122 1;04124 -1;16278 -1;16372 -1;16571 -1;16636 -1;17677 -1;17719 -1;17864 -1;17894 -1;18293 -2;18341 -2;18731 -2;18789 -2;19224 -2;19258 -2;19759 -2;19801 -2;20234 -1;20273 -1;20500 -1;20548 -1;20670 -1;20689 -1;20719 -1;20756 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04124 P005.1756;16278 P005.1739;16372 P005.1693;16571 P005.1724;16636 P005.1694;17677 P005.1740;17719 P005.1697;17864 P005.1726;17894 P005.1698;18293 P005.1741;18341 P005.1701;18731 P005.1728;18789 P005.1702;19224 P005.1742;19258 P005.1705;19759 P005.1730;19801 P005.1706;18293 P005.1743;18341 P005.1709;18731 P005.1732;18789 P005.1710;19224 P005.1744;19258 P005.1713;19759 P005.1734;19801 P005.1714;20234 P005.1745;20273 P005.1717;20500 P005.1736;20548 P005.1718;20670 P005.1746;20689 P005.1721;20719 P005.1738;20756 P005.1722"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-293757) 33554432, degreeTerms% "04122 1;04124 -1;16278 -1;16372 -1;16571 -1;16636 -1;17677 -1;17719 -1;17864 -1;17894 -1;18293 -2;18341 -2;18731 -2;18789 -2;19224 -2;19258 -2;19759 -2;19801 -2;20234 -1;20273 -1;20500 -1;20548 -1;20670 -1;20689 -1;20719 -1;20756 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04122 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4326903) 67108864, degreeTerms% "04122 1;04123 -1;16788 -1;16831 -1;17132 -1;17194 -1;18293 -2;18341 -2;18731 -2;18789 -2;19224 -1;19258 -1;19759 -1;19801 -1;19902 -1;19924 -1;19950 -1;19978 -1;20234 -2;20273 -2;20500 -2;20548 -2;20670 -1;20689 -1;20719 -1;20756 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04123 P005.1751;16788 P005.1752;16831 P005.1699;17132 P005.1727;17194 P005.1700;18293 P005.1741;18341 P005.1701;18731 P005.1728;18789 P005.1702;18293 P005.1761;18341 P005.1703;18731 P005.1759;18789 P005.1704;19224 P005.1742;19258 P005.1705;19759 P005.1730;19801 P005.1706;19902 P005.1762;19924 P005.1715;19950 P005.1760;19978 P005.1716;20234 P005.1745;20273 P005.1717;20500 P005.1736;20548 P005.1718;20234 P005.1750;20273 P005.1719;20500 P005.1737;20548 P005.1720;20670 P005.1746;20689 P005.1721;20719 P005.1738;20756 P005.1722"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-4326903) 67108864, degreeTerms% "04122 1;04123 -1;16788 -1;16831 -1;17132 -1;17194 -1;18293 -2;18341 -2;18731 -2;18789 -2;19224 -1;19258 -1;19759 -1;19801 -1;19902 -1;19924 -1;19950 -1;19978 -1;20234 -2;20273 -2;20500 -2;20548 -2;20670 -1;20689 -1;20719 -1;20756 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00534 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-973801) 67108864, degreeTerms% "00534 1;00536 -1;01461 -1;01757 -1;02805 -2;03284 -2;03535 -1;03651 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00536 P001.0478;01461 P002.0768;01757 P002.0769;02805 P002.0770;03284 P002.0771;02805 P002.0772;03284 P002.0773;03535 P002.0774;03651 P002.0775"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00534 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-43473) 16777216, degreeTerms% "00534 1;00539 -1;01456 -1;01757 -1;02799 -2;03284 -2;03530 -1;03651 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00539 P001.0478;01456 P002.0776;01757 P002.0769;02799 P002.0777;03284 P002.0771;02799 P002.0778;03284 P002.0773;03530 P002.0779;03651 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00534 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1166481) 67108864, degreeTerms% "00534 1;00535 -1;02211 -1;02805 -1;02799 -1;03284 -1;03267 -1;03535 -1;03530 -1;03651 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00535 P001.0604;02211 P002.0780;02799 P002.0777;02805 P002.0770;03284 P002.0771;03267 P002.0781;03530 P002.0779;03535 P002.0774;03651 P002.0775"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (-1166481) 67108864, degreeTerms% "00534 1;00535 -1;02211 -1;02805 -1;02799 -1;03284 -1;03267 -1;03535 -1;03530 -1;03651 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01457 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-724581) 33554432, degreeTerms% "01457 1;01461 -1;04131 -1;04376 -1;05692 -2;06816 -2;08483 -1;09363 -1;07301 -1;07872 -1;10057 -2;10732 -2;11306 -1;11641 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01461 P002.0776;04131 P002.0782;04376 P002.0783;05692 P002.0784;06816 P002.0785;05692 P002.0786;06816 P002.0787;08483 P002.0788;09363 P002.0789;07301 P002.0790;07872 P002.0791;10057 P002.0792;10732 P002.0793;10057 P002.0794;10732 P002.0795;11306 P002.0796;11641 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01457 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-228119) 16777216, degreeTerms% "01457 1;01460 -1;04258 -1;04376 -1;06409 -2;06816 -2;09183 -1;09363 -1;07630 -1;07872 -1;10417 -2;10732 -2;11486 -1;11641 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01460 P002.0776;04258 P002.0818;04376 P002.0783;06409 P002.0799;06816 P002.0785;06409 P002.0800;06816 P002.0787;09183 P002.0801;09363 P002.0789;07630 P002.0819;07872 P002.0791;10417 P002.0803;10732 P002.0793;10417 P002.0804;10732 P002.0795;11486 P002.0805;11641 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01457 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-288709) 67108864, degreeTerms% "01457 1;01459 -1;05268 -1;05692 -1;06409 -1;06816 -1;08397 -1;08483 -1;09183 -1;09363 -1;09805 -1;10057 -1;10417 -1;10732 -1;11081 -1;11306 -1;11486 -1;11641 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01459 P002.0806;05268 P002.0807;05692 P002.0784;06409 P002.0799;06816 P002.0785;08397 P002.0808;08483 P002.0788;09183 P002.0801;09363 P002.0789;09805 P002.0809;10057 P002.0792;10417 P002.0803;10732 P002.0793;11081 P002.0810;11306 P002.0796;11486 P002.0805;11641 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02592
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02608

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01457 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-288709) 67108864, degreeTerms% "01457 1;01459 -1;05268 -1;05692 -1;06409 -1;06816 -1;08397 -1;08483 -1;09183 -1;09363 -1;09805 -1;10057 -1;10417 -1;10732 -1;11081 -1;11306 -1;11486 -1;11641 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01459 P002.0806;05268 P002.0807;05692 P002.0784;06409 P002.0799;06816 P002.0785;08397 P002.0808;08483 P002.0788;09183 P002.0801;09363 P002.0789;09805 P002.0809;10057 P002.0792;10417 P002.0803;10732 P002.0793;11081 P002.0810;11306 P002.0796;11486 P002.0805;11641 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01457 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-107599) 33554432, degreeTerms% "01457 1;01458 -1;07102 -1;07301 -1;07630 -1;07872 -1;09805 -2;10057 -2;10417 -2;10732 -2;11081 -1;11306 -1;11486 -1;11641 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01458 P002.0776;07102 P002.0811;07301 P002.0790;07630 P002.0819;07872 P002.0791;09805 P002.0809;10057 P002.0792;10417 P002.0803;10732 P002.0793;09805 P002.0812;10057 P002.0794;10417 P002.0804;10732 P002.0795;11081 P002.0810;11306 P002.0796;11486 P002.0805;11641 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04127 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-269221) 16777216, degreeTerms% "04127 1;04131 -1;16001 -1;16075 -1;16376 -2;16641 -2;17720 -1;17895 -1;16834 -2;17197 -2;18343 -4;18791 -4;19301 -2;19853 -2;19925 -1;19979 -1;20323 -2;20608 -2;20727 -1;20784 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04131 P002.0782;16001 P005.1771;16075 P005.1772;16376 P005.1773;16641 P005.1774;16376 P005.1775;16641 P005.1776;17720 P005.1777;17895 P005.1778;16834 P005.1779;17197 P005.1780;18343 P005.1781;18791 P005.1782;18343 P005.1783;18791 P005.1784;19301 P005.1785;19853 P005.1786;16834 P005.1787;17197 P005.1788;18343 P005.1789;18791 P005.1790;18343 P005.1791;18791 P005.1792;19301 P005.1793;19853 P005.1794;19925 P005.1795;19979 P005.1796;20323 P005.1797;20608 P005.1798;20323 P005.1799;20608 P005.1800;20727 P005.1801;20784 P005.1802"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04127 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-8825) 16777216, degreeTerms% "04127 1;04130 -1;16046 -1;16075 -1;16579 -2;16641 -2;17867 -1;17895 -1;17135 -2;17197 -2;18736 -4;18791 -4;19802 -2;19853 -2;19952 -1;19979 -1;20550 -2;20608 -2;20757 -1;20784 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04130 P002.0782;16046 P005.1803;16075 P005.1772;16579 P005.1804;16641 P005.1774;16579 P005.1805;16641 P005.1776;17867 P005.1806;17895 P005.1778;17135 P005.1807;17197 P005.1780;18736 P005.1808;18791 P005.1782;18736 P005.1809;18791 P005.1784;19802 P005.1810;19853 P005.1786;17135 P005.1811;17197 P005.1788;18736 P005.1812;18791 P005.1790;18736 P005.1813;18791 P005.1792;19802 P005.1814;19853 P005.1794;19952 P005.1815;19979 P005.1796;20550 P005.1816;20608 P005.1798;20550 P005.1817;20608 P005.1800;20757 P005.1818;20784 P005.1802"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04127 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-130717) 67108864, degreeTerms% "04127 1;04129 -1;16311 -1;16376 -1;16579 -1;16641 -1;17706 -1;17720 -1;17867 -1;17895 -1;18298 -2;18343 -2;18736 -2;18791 -2;19259 -2;19301 -2;19802 -2;19853 -2;20275 -1;20323 -1;20550 -1;20608 -1;20690 -1;20727 -1;20757 -1;20784 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04129 P005.1819;16311 P005.1820;16376 P005.1773;16579 P005.1804;16641 P005.1774;17706 P005.1821;17720 P005.1777;17867 P005.1806;17895 P005.1778;18298 P005.1822;18343 P005.1781;18736 P005.1808;18791 P005.1782;19259 P005.1823;19301 P005.1785;19802 P005.1810;19853 P005.1786;18298 P005.1824;18343 P005.1789;18736 P005.1812;18791 P005.1790;19259 P005.1825;19301 P005.1793;19802 P005.1814;19853 P005.1794;20275 P005.1826;20323 P005.1797;20550 P005.1816;20608 P005.1798;20690 P005.1827;20727 P005.1801;20757 P005.1818;20784 P005.1802"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-130717) 67108864, degreeTerms% "04127 1;04129 -1;16311 -1;16376 -1;16579 -1;16641 -1;17706 -1;17720 -1;17867 -1;17895 -1;18298 -2;18343 -2;18736 -2;18791 -2;19259 -2;19301 -2;19802 -2;19853 -2;20275 -1;20323 -1;20550 -1;20608 -1;20690 -1;20727 -1;20757 -1;20784 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04127 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-19003) 2097152, degreeTerms% "04127 1;04128 -1;16791 -1;16834 -1;17135 -1;17197 -1;18298 -2;18343 -2;18736 -2;18791 -2;19259 -1;19301 -1;19802 -1;19853 -1;19904 -1;19925 -1;19952 -1;19979 -1;20275 -2;20323 -2;20550 -2;20608 -2;20690 -1;20727 -1;20757 -1;20784 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04128 P005.1828;16791 P005.1829;16834 P005.1779;17135 P005.1807;17197 P005.1780;18298 P005.1822;18343 P005.1781;18736 P005.1808;18791 P005.1782;18298 P005.1830;18343 P005.1783;18736 P005.1809;18791 P005.1784;19259 P005.1823;19301 P005.1785;19802 P005.1810;19853 P005.1786;19904 P005.1831;19925 P005.1795;19952 P005.1815;19979 P005.1796;20275 P005.1826;20323 P005.1797;20550 P005.1816;20608 P005.1798;20275 P005.1832;20323 P005.1799;20550 P005.1817;20608 P005.1800;20690 P005.1827;20727 P005.1801;20757 P005.1818;20784 P005.1802"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-19003) 2097152, degreeTerms% "04127 1;04128 -1;16791 -1;16834 -1;17135 -1;17197 -1;18298 -2;18343 -2;18736 -2;18791 -2;19259 -1;19301 -1;19802 -1;19853 -1;19904 -1;19925 -1;19952 -1;19979 -1;20275 -2;20323 -2;20550 -2;20608 -2;20690 -1;20727 -1;20757 -1;20784 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00570 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1726771) 16777216, degreeTerms% "00570 1;00574 -1;01482 -1;01774 -1;02818 -1;03306 -1;02860 -1;03322 -1;03560 -1;03685 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00574 P001.0478;01482 P002.0776;01774 P002.0769;02818 P002.0777;03306 P002.0771;02860 P002.0778;03322 P002.0773;03560 P002.0813;03685 P002.0775"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00570 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-942625) 16777216, degreeTerms% "00570 1;00573 -1;01513 -1;01774 -1;02875 -1;03306 -1;02896 -1;03322 -1;03575 -1;03685 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00573 P001.0478;01513 P002.0768;01774 P002.0769;02875 P002.0770;03306 P002.0771;02896 P002.0772;03322 P002.0773;03575 P002.0774;03685 P002.0775"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00570 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2618799) 33554432, degreeTerms% "00570 1;00572 -1;02100 -1;02818 -1;02875 -1;03306 -1;03206 -1;03560 -1;03575 -1;03685 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00572 P001.0478;02100 P002.0780;02818 P002.0777;02875 P002.0770;03306 P002.0771;03206 P002.0781;03560 P002.0813;03575 P002.0774;03685 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00570 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-7923517) 67108864, degreeTerms% "00570 1;00571 -1;02232 -1;02860 -1;02896 -1;03322 -1;03206 -1;03560 -1;03575 -1;03685 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00571 P001.0478;02232 P002.0814;02860 P002.0778;02896 P002.0772;03322 P002.0773;03206 P002.0781;03560 P002.0813;03575 P002.0774;03685 P002.0775"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01477 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-377677) 33554432, degreeTerms% "01477 1;01482 -1;04137 -1;04382 -1;05697 -1;06823 -1;05711 -1;06829 -1;08493 -1;09375 -1;07313 -1;07891 -1;10069 -1;10744 -1;10083 -1;10758 -1;11313 -1;11648 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01482 P002.0776;04137 P002.0782;04382 P002.0783;05697 P002.0784;06823 P002.0785;05711 P002.0786;06829 P002.0787;08493 P002.0815;09375 P002.0789;07313 P002.0790;07891 P002.0791;10069 P002.0792;10744 P002.0793;10083 P002.0794;10758 P002.0795;11313 P002.0796;11648 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01477 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1453005) 67108864, degreeTerms% "01477 1;01481 -1;04265 -1;04382 -1;06416 -1;06823 -1;06423 -1;06829 -1;09190 -1;09375 -1;07643 -1;07891 -1;10424 -1;10744 -1;10438 -1;10758 -1;11493 -1;11648 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01481 P002.0776;04265 P002.0798;04382 P002.0783;06416 P002.0799;06823 P002.0785;06423 P002.0800;06829 P002.0787;09190 P002.0801;09375 P002.0789;07643 P002.0802;07891 P002.0791;10424 P002.0803;10744 P002.0793;10438 P002.0804;10758 P002.0795;11493 P002.0805;11648 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01477 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1325755) 67108864, degreeTerms% "01477 1;01480 -1;05226 -1;05697 -1;06416 -1;06823 -1;08356 -1;08493 -1;09190 -1;09375 -1;09812 -1;10069 -1;10424 -1;10744 -1;11088 -1;11313 -1;11493 -1;11648 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01480 P002.0776;05226 P002.0807;05697 P002.0784;06416 P002.0799;06823 P002.0785;08356 P002.0808;08493 P002.0815;09190 P002.0801;09375 P002.0789;09812 P002.0809;10069 P002.0792;10424 P002.0803;10744 P002.0793;11088 P002.0810;11313 P002.0796;11493 P002.0805;11648 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01477 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-236409) 8388608, degreeTerms% "01477 1;01479 -1;05275 -1;05711 -1;06423 -1;06829 -1;08356 -1;08493 -1;09190 -1;09375 -1;09826 -1;10083 -1;10438 -1;10758 -1;11088 -1;11313 -1;11493 -1;11648 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01479 P002.0776;05275 P002.0816;05711 P002.0786;06423 P002.0800;06829 P002.0787;08356 P002.0808;08493 P002.0815;09190 P002.0801;09375 P002.0789;09826 P002.0812;10083 P002.0794;10438 P002.0804;10758 P002.0795;11088 P002.0810;11313 P002.0796;11493 P002.0805;11648 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02608
end
end

/- ENReplay.Batches.Degree.B0041 -/
section
section
namespace EN.Certificate.ReplayDegreeRows.Rows02624

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01477 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-526317) 33554432, degreeTerms% "01477 1;01478 -1;07115 -1;07313 -1;07643 -1;07891 -1;09812 -1;10069 -1;10424 -1;10744 -1;09826 -1;10083 -1;10438 -1;10758 -1;11088 -1;11313 -1;11493 -1;11648 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01478 P002.0776;07115 P002.0811;07313 P002.0790;07643 P002.0802;07891 P002.0791;09812 P002.0809;10069 P002.0792;10424 P002.0803;10744 P002.0793;09826 P002.0812;10083 P002.0794;10438 P002.0804;10758 P002.0795;11088 P002.0810;11313 P002.0796;11493 P002.0805;11648 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04132 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-38939) 2097152, degreeTerms% "04132 1;04137 -1;16002 -1;16076 -1;16377 -1;16642 -1;16379 -1;16643 -1;17722 -1;17897 -1;16836 -2;17200 -2;18345 -2;18793 -2;18347 -2;18795 -2;19302 -2;19854 -2;19928 -1;19982 -1;20324 -1;20609 -1;20325 -1;20610 -1;20728 -1;20785 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04137 P002.0782;16002 P005.1771;16076 P005.1772;16377 P005.1773;16642 P005.1774;16379 P005.1775;16643 P005.1776;17722 P005.1833;17897 P005.1778;16836 P005.1779;17200 P005.1780;18345 P005.1781;18793 P005.1782;18347 P005.1783;18795 P005.1784;19302 P005.1785;19854 P005.1786;16836 P005.1787;17200 P005.1788;18345 P005.1789;18793 P005.1790;18347 P005.1791;18795 P005.1792;19302 P005.1793;19854 P005.1794;19928 P005.1795;19982 P005.1796;20324 P005.1797;20609 P005.1798;20325 P005.1799;20610 P005.1800;20728 P005.1801;20785 P005.1802"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04132 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (340057) 16777216, degreeTerms% "04132 1;04136 -1;16047 -1;16076 -1;16580 -1;16642 -1;16581 -1;16643 -1;17868 -1;17897 -1;17137 -2;17200 -2;18737 -2;18793 -2;18739 -2;18795 -2;19803 -2;19854 -2;19954 -1;19982 -1;20551 -1;20609 -1;20552 -1;20610 -1;20758 -1;20785 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04136 P002.0782;16047 P005.1803;16076 P005.1772;16580 P005.1804;16642 P005.1774;16581 P005.1805;16643 P005.1776;17868 P005.1806;17897 P005.1778;17137 P005.1807;17200 P005.1780;18737 P005.1808;18793 P005.1782;18739 P005.1809;18795 P005.1784;19803 P005.1810;19854 P005.1786;17137 P005.1811;17200 P005.1788;18737 P005.1812;18793 P005.1790;18739 P005.1813;18795 P005.1792;19803 P005.1814;19854 P005.1794;19954 P005.1815;19982 P005.1796;20551 P005.1816;20609 P005.1798;20552 P005.1817;20610 P005.1800;20758 P005.1818;20785 P005.1802"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04132 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (944595) 67108864, degreeTerms% "04132 1;04135 -1;16305 -1;16377 -1;16580 -1;16642 -1;17700 -1;17722 -1;17868 -1;17897 -1;18299 -2;18345 -2;18737 -2;18793 -2;19260 -2;19302 -2;19803 -2;19854 -2;20276 -1;20324 -1;20551 -1;20609 -1;20691 -1;20728 -1;20758 -1;20785 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04135 P002.0782;16305 P005.1820;16377 P005.1773;16580 P005.1804;16642 P005.1774;17700 P005.1821;17722 P005.1833;17868 P005.1806;17897 P005.1778;18299 P005.1822;18345 P005.1781;18737 P005.1808;18793 P005.1782;19260 P005.1823;19302 P005.1785;19803 P005.1810;19854 P005.1786;18299 P005.1824;18345 P005.1789;18737 P005.1812;18793 P005.1790;19260 P005.1825;19302 P005.1793;19803 P005.1814;19854 P005.1794;20276 P005.1826;20324 P005.1797;20551 P005.1816;20609 P005.1798;20691 P005.1827;20728 P005.1801;20758 P005.1818;20785 P005.1802"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04132 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-509241) 67108864, degreeTerms% "04132 1;04134 -1;16312 -1;16379 -1;16581 -1;16643 -1;17700 -1;17722 -1;17868 -1;17897 -1;18301 -2;18347 -2;18739 -2;18795 -2;19260 -2;19302 -2;19803 -2;19854 -2;20277 -1;20325 -1;20552 -1;20610 -1;20691 -1;20728 -1;20758 -1;20785 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04134 P002.0782;16312 P005.1834;16379 P005.1775;16581 P005.1805;16643 P005.1776;17700 P005.1821;17722 P005.1833;17868 P005.1806;17897 P005.1778;18301 P005.1830;18347 P005.1783;18739 P005.1809;18795 P005.1784;19260 P005.1823;19302 P005.1785;19803 P005.1810;19854 P005.1786;18301 P005.1835;18347 P005.1791;18739 P005.1813;18795 P005.1792;19260 P005.1825;19302 P005.1793;19803 P005.1814;19854 P005.1794;20277 P005.1832;20325 P005.1799;20552 P005.1817;20610 P005.1800;20691 P005.1827;20728 P005.1801;20758 P005.1818;20785 P005.1802"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.DegreeTransfer.Extensions.x4_127_3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04132 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (454421) 67108864, degreeTerms% "04132 1;04133 -1;16793 -1;16836 -1;17137 -1;17200 -1;18299 -1;18345 -1;18737 -1;18793 -1;18301 -1;18347 -1;18739 -1;18795 -1;19260 -1;19302 -1;19803 -1;19854 -1;19906 -1;19928 -1;19954 -1;19982 -1;20276 -1;20324 -1;20551 -1;20609 -1;20277 -1;20325 -1;20552 -1;20610 -1;20691 -1;20728 -1;20758 -1;20785 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04133 P005.1828;16793 P005.1829;16836 P005.1779;17137 P005.1807;17200 P005.1780;18299 P005.1822;18345 P005.1781;18737 P005.1808;18793 P005.1782;18301 P005.1830;18347 P005.1783;18739 P005.1809;18795 P005.1784;19260 P005.1823;19302 P005.1785;19803 P005.1810;19854 P005.1786;19906 P005.1831;19928 P005.1795;19954 P005.1815;19982 P005.1796;20276 P005.1826;20324 P005.1797;20551 P005.1816;20609 P005.1798;20277 P005.1832;20325 P005.1799;20552 P005.1817;20610 P005.1800;20691 P005.1827;20728 P005.1801;20758 P005.1818;20785 P005.1802"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (454421) 67108864, degreeTerms% "04132 1;04133 -1;16793 -1;16836 -1;17137 -1;17200 -1;18299 -1;18345 -1;18737 -1;18793 -1;18301 -1;18347 -1;18739 -1;18795 -1;19260 -1;19302 -1;19803 -1;19854 -1;19906 -1;19928 -1;19954 -1;19982 -1;20276 -1;20324 -1;20551 -1;20609 -1;20277 -1;20325 -1;20552 -1;20610 -1;20691 -1;20728 -1;20758 -1;20785 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01494 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1037433) 67108864, degreeTerms% "01494 1;01498 -1;04143 -1;04387 -1;05718 -2;06835 -2;08499 -1;09381 -1;07307 -1;07884 -1;10076 -2;10751 -2;11319 -1;11654 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01498 P002.0776;04143 P002.0782;04387 P002.0783;05718 P002.0784;06835 P002.0785;05718 P002.0786;06835 P002.0787;08499 P002.0788;09381 P002.0789;07307 P002.0790;07884 P002.0791;10076 P002.0792;10751 P002.0793;10076 P002.0794;10751 P002.0795;11319 P002.0796;11654 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01494 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-447257) 67108864, degreeTerms% "01494 1;01497 -1;04271 -1;04387 -1;06430 -2;06835 -2;09196 -1;09381 -1;07636 -1;07884 -1;10431 -2;10751 -2;11499 -1;11654 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01497 P002.0776;04271 P002.0798;04387 P002.0783;06430 P002.0799;06835 P002.0785;06430 P002.0800;06835 P002.0787;09196 P002.0801;09381 P002.0789;07636 P002.0802;07884 P002.0791;10431 P002.0803;10751 P002.0793;10431 P002.0804;10751 P002.0795;11499 P002.0805;11654 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01494 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-544413) 33554432, degreeTerms% "01494 1;01496 -1;05282 -1;05718 -1;06430 -1;06835 -1;08403 -1;08499 -1;09196 -1;09381 -1;09819 -1;10076 -1;10431 -1;10751 -1;11094 -1;11319 -1;11499 -1;11654 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01496 P002.0806;05282 P002.0807;05718 P002.0784;06430 P002.0799;06835 P002.0785;08403 P002.0808;08499 P002.0788;09196 P002.0801;09381 P002.0789;09819 P002.0809;10076 P002.0792;10431 P002.0803;10751 P002.0793;11094 P002.0810;11319 P002.0796;11499 P002.0805;11654 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def row10 : WeightedRow := ⟨mkRat (-544413) 33554432, degreeTerms% "01494 1;01496 -1;05282 -1;05718 -1;06430 -1;06835 -1;08403 -1;08499 -1;09196 -1;09381 -1;09819 -1;10076 -1;10431 -1;10751 -1;11094 -1;11319 -1;11499 -1;11654 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01494 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1104105) 67108864, degreeTerms% "01494 1;01495 -1;07108 -1;07307 -1;07636 -1;07884 -1;09819 -2;10076 -2;10431 -2;10751 -2;11094 -1;11319 -1;11499 -1;11654 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01495 P002.0776;07108 P002.0811;07307 P002.0790;07636 P002.0802;07884 P002.0791;09819 P002.0809;10076 P002.0792;10431 P002.0803;10751 P002.0793;09819 P002.0812;10076 P002.0794;10431 P002.0804;10751 P002.0795;11094 P002.0810;11319 P002.0796;11499 P002.0805;11654 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04138 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2645279) 67108864, degreeTerms% "04138 1;04143 -1;16003 -1;16077 -1;16380 -2;16644 -2;17723 -1;17898 -1;16835 -1;17199 -1;18346 -2;18794 -2;19303 -1;19855 -1;16837 -1;17201 -1;18348 -2;18796 -2;19304 -1;19856 -1;19927 -1;19981 -1;20326 -2;20611 -2;20729 -1;20786 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04143 P002.0782;16003 P005.1771;16077 P005.1772;16380 P005.1773;16644 P005.1774;16380 P005.1775;16644 P005.1776;17723 P005.1777;17898 P005.1778;16835 P005.1779;17199 P005.1780;18346 P005.1781;18794 P005.1782;18346 P005.1783;18794 P005.1784;19303 P005.1785;19855 P005.1786;16837 P005.1787;17201 P005.1788;18348 P005.1789;18796 P005.1790;18348 P005.1791;18796 P005.1792;19304 P005.1793;19856 P005.1794;19927 P005.1795;19981 P005.1796;20326 P005.1797;20611 P005.1798;20326 P005.1799;20611 P005.1800;20729 P005.1801;20786 P005.1802"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04138 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (39067) 33554432, degreeTerms% "04138 1;04142 -1;16048 -1;16077 -1;16582 -2;16644 -2;17869 -1;17898 -1;17136 -1;17199 -1;18738 -2;18794 -2;19804 -1;19855 -1;17138 -1;17201 -1;18740 -2;18796 -2;19805 -1;19856 -1;19953 -1;19981 -1;20553 -2;20611 -2;20759 -1;20786 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04142 P002.0782;16048 P005.1803;16077 P005.1772;16582 P005.1804;16644 P005.1774;16582 P005.1805;16644 P005.1776;17869 P005.1806;17898 P005.1778;17136 P005.1807;17199 P005.1780;18738 P005.1808;18794 P005.1782;18738 P005.1809;18794 P005.1784;19804 P005.1810;19855 P005.1786;17138 P005.1811;17201 P005.1788;18740 P005.1812;18796 P005.1790;18740 P005.1813;18796 P005.1792;19805 P005.1814;19856 P005.1794;19953 P005.1815;19981 P005.1796;20553 P005.1816;20611 P005.1798;20553 P005.1817;20611 P005.1800;20759 P005.1818;20786 P005.1802"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04138 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (7929) 1048576, degreeTerms% "04138 1;04141 -1;16313 -1;16380 -1;16582 -1;16644 -1;17707 -1;17723 -1;17869 -1;17898 -1;18300 -1;18346 -1;18738 -1;18794 -1;19261 -1;19303 -1;19804 -1;19855 -1;18302 -1;18348 -1;18740 -1;18796 -1;19262 -1;19304 -1;19805 -1;19856 -1;20278 -1;20326 -1;20553 -1;20611 -1;20692 -1;20729 -1;20759 -1;20786 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04141 P005.1819;16313 P005.1820;16380 P005.1773;16582 P005.1804;16644 P005.1774;17707 P005.1821;17723 P005.1777;17869 P005.1806;17898 P005.1778;18300 P005.1822;18346 P005.1781;18738 P005.1808;18794 P005.1782;19261 P005.1823;19303 P005.1785;19804 P005.1810;19855 P005.1786;18302 P005.1824;18348 P005.1789;18740 P005.1812;18796 P005.1790;19262 P005.1825;19304 P005.1793;19805 P005.1814;19856 P005.1794;20278 P005.1826;20326 P005.1797;20553 P005.1816;20611 P005.1798;20692 P005.1827;20729 P005.1801;20759 P005.1818;20786 P005.1802"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (7929) 1048576, degreeTerms% "04138 1;04141 -1;16313 -1;16380 -1;16582 -1;16644 -1;17707 -1;17723 -1;17869 -1;17898 -1;18300 -1;18346 -1;18738 -1;18794 -1;19261 -1;19303 -1;19804 -1;19855 -1;18302 -1;18348 -1;18740 -1;18796 -1;19262 -1;19304 -1;19805 -1;19856 -1;20278 -1;20326 -1;20553 -1;20611 -1;20692 -1;20729 -1;20759 -1;20786 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02624
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02640

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04138 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-696991) 67108864, degreeTerms% "04138 1;04140 -1;16792 -1;16835 -1;17136 -1;17199 -1;18300 -2;18346 -2;18738 -2;18794 -2;19261 -1;19303 -1;19804 -1;19855 -1;19905 -1;19927 -1;19953 -1;19981 -1;20278 -2;20326 -2;20553 -2;20611 -2;20692 -1;20729 -1;20759 -1;20786 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04140 P002.0782;16792 P005.1829;16835 P005.1779;17136 P005.1807;17199 P005.1780;18300 P005.1822;18346 P005.1781;18738 P005.1808;18794 P005.1782;18300 P005.1830;18346 P005.1783;18738 P005.1809;18794 P005.1784;19261 P005.1823;19303 P005.1785;19804 P005.1810;19855 P005.1786;19905 P005.1831;19927 P005.1795;19953 P005.1815;19981 P005.1796;20278 P005.1826;20326 P005.1797;20553 P005.1816;20611 P005.1798;20278 P005.1832;20326 P005.1799;20553 P005.1817;20611 P005.1800;20692 P005.1827;20729 P005.1801;20759 P005.1818;20786 P005.1802"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04138 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-965195) 67108864, degreeTerms% "04138 1;04139 -1;16794 -1;16837 -1;17138 -1;17201 -1;18302 -2;18348 -2;18740 -2;18796 -2;19262 -1;19304 -1;19805 -1;19856 -1;19905 -1;19927 -1;19953 -1;19981 -1;20278 -2;20326 -2;20553 -2;20611 -2;20692 -1;20729 -1;20759 -1;20786 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04139 P002.0782;16794 P005.1836;16837 P005.1787;17138 P005.1811;17201 P005.1788;18302 P005.1824;18348 P005.1789;18740 P005.1812;18796 P005.1790;18302 P005.1835;18348 P005.1791;18740 P005.1813;18796 P005.1792;19262 P005.1825;19304 P005.1793;19805 P005.1814;19856 P005.1794;19905 P005.1831;19927 P005.1795;19953 P005.1815;19981 P005.1796;20278 P005.1826;20326 P005.1797;20553 P005.1816;20611 P005.1798;20278 P005.1832;20326 P005.1799;20553 P005.1817;20611 P005.1800;20692 P005.1827;20729 P005.1801;20759 P005.1818;20786 P005.1802"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.DegreeTransfer.Extensions.x4_127_5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00556 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-219431) 33554432, degreeTerms% "00556 1;00559 -1;01519 -1;01769 -1;02881 -1;03300 -1;02902 -1;03317 -1;03581 -1;03679 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00559 P001.0478;01519 P002.0768;01769 P002.0769;02881 P002.0770;03300 P002.0771;02902 P002.0772;03317 P002.0773;03581 P002.0774;03679 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00556 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-390083) 33554432, degreeTerms% "00556 1;00569 -1;01476 -1;01769 -1;02813 -1;03300 -1;02854 -1;03317 -1;03553 -1;03679 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00569 P001.0478;01476 P002.0776;01769 P002.0769;02813 P002.0817;03300 P002.0771;02854 P002.0778;03317 P002.0773;03553 P002.0813;03679 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00556 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-848761) 67108864, degreeTerms% "00556 1;00558 -1;02095 -1;02881 -1;02813 -1;03300 -1;03202 -1;03581 -1;03553 -1;03679 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00558 P001.0478;02095 P002.0780;02813 P002.0817;02881 P002.0770;03300 P002.0771;03202 P002.0781;03553 P002.0813;03581 P002.0774;03679 P002.0775"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00556 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2274567) 67108864, degreeTerms% "00556 1;00557 -1;02227 -1;02902 -1;02854 -1;03317 -1;03202 -1;03581 -1;03553 -1;03679 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00557 P001.0478;02227 P002.0814;02854 P002.0778;02902 P002.0772;03317 P002.0773;03202 P002.0781;03553 P002.0813;03581 P002.0774;03679 P002.0775"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01514 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-399549) 33554432, degreeTerms% "01514 1;01519 -1;04149 -1;04393 -1;05725 -1;06842 -1;05732 -1;06848 -1;08506 -1;09394 -1;07319 -1;07904 -1;10090 -1;10772 -1;10097 -1;10779 -1;11339 -1;11679 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01519 P002.0776;04149 P002.0782;04393 P002.0783;05725 P002.0784;06842 P002.0785;05732 P002.0786;06848 P002.0787;08506 P002.0788;09394 P002.0789;07319 P002.0790;07904 P002.0791;10090 P002.0792;10772 P002.0793;10097 P002.0794;10779 P002.0795;11339 P002.0796;11679 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01514 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-593151) 67108864, degreeTerms% "01514 1;01518 -1;04264 -1;04393 -1;06437 -1;06842 -1;06451 -1;06848 -1;09209 -1;09394 -1;07642 -1;07904 -1;10452 -1;10772 -1;10459 -1;10779 -1;11524 -1;11679 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01518 P002.0776;04264 P002.0818;04393 P002.0783;06437 P002.0799;06842 P002.0785;06451 P002.0800;06848 P002.0787;09209 P002.0801;09394 P002.0789;07642 P002.0819;07904 P002.0791;10452 P002.0803;10772 P002.0793;10459 P002.0804;10779 P002.0795;11524 P002.0805;11679 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01514 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-122229) 8388608, degreeTerms% "01514 1;01517 -1;05289 -1;05725 -1;06437 -1;06842 -1;08410 -1;08506 -1;09209 -1;09394 -1;09833 -1;10090 -1;10452 -1;10772 -1;11114 -1;11339 -1;11524 -1;11679 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01517 P002.0776;05289 P002.0807;05725 P002.0784;06437 P002.0799;06842 P002.0785;08410 P002.0808;08506 P002.0788;09209 P002.0801;09394 P002.0789;09833 P002.0809;10090 P002.0792;10452 P002.0803;10772 P002.0793;11114 P002.0810;11339 P002.0796;11524 P002.0805;11679 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01514 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-342851) 33554432, degreeTerms% "01514 1;01516 -1;05303 -1;05732 -1;06451 -1;06848 -1;08410 -1;08506 -1;09209 -1;09394 -1;09840 -1;10097 -1;10459 -1;10779 -1;11114 -1;11339 -1;11524 -1;11679 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01516 P002.0776;05303 P002.0816;05732 P002.0786;06451 P002.0800;06848 P002.0787;08410 P002.0808;08506 P002.0788;09209 P002.0801;09394 P002.0789;09840 P002.0812;10097 P002.0794;10459 P002.0804;10779 P002.0795;11114 P002.0810;11339 P002.0796;11524 P002.0805;11679 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01514 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-593251) 67108864, degreeTerms% "01514 1;01515 -1;07122 -1;07319 -1;07642 -1;07904 -1;09833 -1;10090 -1;10452 -1;10772 -1;09840 -1;10097 -1;10459 -1;10779 -1;11114 -1;11339 -1;11524 -1;11679 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01515 P002.0776;07122 P002.0811;07319 P002.0790;07642 P002.0819;07904 P002.0791;09833 P002.0809;10090 P002.0792;10452 P002.0803;10772 P002.0793;09840 P002.0812;10097 P002.0794;10459 P002.0804;10779 P002.0795;11114 P002.0810;11339 P002.0796;11524 P002.0805;11679 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04144 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (620709) 67108864, degreeTerms% "04144 1;04149 -1;16004 -1;16078 -1;16381 -1;16645 -1;16382 -1;16646 -1;17724 -1;17900 -1;16838 -2;17203 -2;18349 -2;18798 -2;18350 -2;18799 -2;19307 -2;19860 -2;19929 -1;19984 -1;20329 -1;20615 -1;20330 -1;20616 -1;20732 -1;20790 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04149 P002.0782;16004 P005.1771;16078 P005.1772;16381 P005.1773;16645 P005.1774;16382 P005.1775;16646 P005.1776;17724 P005.1777;17900 P005.1778;16838 P005.1779;17203 P005.1780;18349 P005.1781;18798 P005.1782;18350 P005.1783;18799 P005.1784;19307 P005.1785;19860 P005.1786;16838 P005.1787;17203 P005.1788;18349 P005.1789;18798 P005.1790;18350 P005.1791;18799 P005.1792;19307 P005.1793;19860 P005.1794;19929 P005.1795;19984 P005.1796;20329 P005.1797;20615 P005.1798;20330 P005.1799;20616 P005.1800;20732 P005.1801;20790 P005.1802"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04144 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (394183) 67108864, degreeTerms% "04144 1;04148 -1;16049 -1;16078 -1;16583 -1;16645 -1;16585 -1;16646 -1;17871 -1;17900 -1;17140 -2;17203 -2;18742 -2;18798 -2;18743 -2;18799 -2;19809 -2;19860 -2;19956 -1;19984 -1;20557 -1;20615 -1;20558 -1;20616 -1;20763 -1;20790 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04148 P002.0782;16049 P005.1803;16078 P005.1772;16583 P005.1804;16645 P005.1774;16585 P005.1805;16646 P005.1776;17871 P005.1806;17900 P005.1778;17140 P005.1807;17203 P005.1780;18742 P005.1808;18798 P005.1782;18743 P005.1809;18799 P005.1784;19809 P005.1810;19860 P005.1786;17140 P005.1811;17203 P005.1788;18742 P005.1812;18798 P005.1790;18743 P005.1813;18799 P005.1792;19809 P005.1814;19860 P005.1794;19956 P005.1815;19984 P005.1796;20557 P005.1816;20615 P005.1798;20558 P005.1817;20616 P005.1800;20763 P005.1818;20790 P005.1802"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04144 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-498775) 67108864, degreeTerms% "04144 1;04147 -1;16314 -1;16381 -1;16583 -1;16645 -1;17708 -1;17724 -1;17871 -1;17900 -1;18303 -2;18349 -2;18742 -2;18798 -2;19265 -2;19307 -2;19809 -2;19860 -2;20281 -1;20329 -1;20557 -1;20615 -1;20695 -1;20732 -1;20763 -1;20790 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04147 P002.0782;16314 P005.1820;16381 P005.1773;16583 P005.1804;16645 P005.1774;17708 P005.1821;17724 P005.1777;17871 P005.1806;17900 P005.1778;18303 P005.1822;18349 P005.1781;18742 P005.1808;18798 P005.1782;19265 P005.1823;19307 P005.1785;19809 P005.1810;19860 P005.1786;18303 P005.1824;18349 P005.1789;18742 P005.1812;18798 P005.1790;19265 P005.1825;19307 P005.1793;19809 P005.1814;19860 P005.1794;20281 P005.1826;20329 P005.1797;20557 P005.1816;20615 P005.1798;20695 P005.1827;20732 P005.1801;20763 P005.1818;20790 P005.1802"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04144 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (431531) 67108864, degreeTerms% "04144 1;04146 -1;16316 -1;16382 -1;16585 -1;16646 -1;17708 -1;17724 -1;17871 -1;17900 -1;18304 -2;18350 -2;18743 -2;18799 -2;19265 -2;19307 -2;19809 -2;19860 -2;20282 -1;20330 -1;20558 -1;20616 -1;20695 -1;20732 -1;20763 -1;20790 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04146 P002.0782;16316 P005.1834;16382 P005.1775;16585 P005.1805;16646 P005.1776;17708 P005.1821;17724 P005.1777;17871 P005.1806;17900 P005.1778;18304 P005.1830;18350 P005.1783;18743 P005.1809;18799 P005.1784;19265 P005.1823;19307 P005.1785;19809 P005.1810;19860 P005.1786;18304 P005.1835;18350 P005.1791;18743 P005.1813;18799 P005.1792;19265 P005.1825;19307 P005.1793;19809 P005.1814;19860 P005.1794;20282 P005.1832;20330 P005.1799;20558 P005.1817;20616 P005.1800;20695 P005.1827;20732 P005.1801;20763 P005.1818;20790 P005.1802"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.DegreeTransfer.Extensions.x4_127_3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04144 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-12191) 8388608, degreeTerms% "04144 1;04145 -1;16795 -1;16838 -1;17140 -1;17203 -1;18303 -1;18349 -1;18742 -1;18798 -1;18304 -1;18350 -1;18743 -1;18799 -1;19265 -1;19307 -1;19809 -1;19860 -1;19907 -1;19929 -1;19956 -1;19984 -1;20281 -1;20329 -1;20557 -1;20615 -1;20282 -1;20330 -1;20558 -1;20616 -1;20695 -1;20732 -1;20763 -1;20790 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04145 P005.1828;16795 P005.1829;16838 P005.1779;17140 P005.1807;17203 P005.1780;18303 P005.1822;18349 P005.1781;18742 P005.1808;18798 P005.1782;18304 P005.1830;18350 P005.1783;18743 P005.1809;18799 P005.1784;19265 P005.1823;19307 P005.1785;19809 P005.1810;19860 P005.1786;19907 P005.1831;19929 P005.1795;19956 P005.1815;19984 P005.1796;20281 P005.1826;20329 P005.1797;20557 P005.1816;20615 P005.1798;20282 P005.1832;20330 P005.1799;20558 P005.1817;20616 P005.1800;20695 P005.1827;20732 P005.1801;20763 P005.1818;20790 P005.1802"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02640
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02656

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04144 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-12191) 8388608, degreeTerms% "04144 1;04145 -1;16795 -1;16838 -1;17140 -1;17203 -1;18303 -1;18349 -1;18742 -1;18798 -1;18304 -1;18350 -1;18743 -1;18799 -1;19265 -1;19307 -1;19809 -1;19860 -1;19907 -1;19929 -1;19956 -1;19984 -1;20281 -1;20329 -1;20557 -1;20615 -1;20282 -1;20330 -1;20558 -1;20616 -1;20695 -1;20732 -1;20763 -1;20790 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04145 P005.1828;16795 P005.1829;16838 P005.1779;17140 P005.1807;17203 P005.1780;18303 P005.1822;18349 P005.1781;18742 P005.1808;18798 P005.1782;18304 P005.1830;18350 P005.1783;18743 P005.1809;18799 P005.1784;19265 P005.1823;19307 P005.1785;19809 P005.1810;19860 P005.1786;19907 P005.1831;19929 P005.1795;19956 P005.1815;19984 P005.1796;20281 P005.1826;20329 P005.1797;20557 P005.1816;20615 P005.1798;20282 P005.1832;20330 P005.1799;20558 P005.1817;20616 P005.1800;20695 P005.1827;20732 P005.1801;20763 P005.1818;20790 P005.1802"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00605 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-518813) 67108864, degreeTerms% "00605 1;00609 -1;01540 -1;01790 -1;02805 -1;03355 -1;02944 -1;03479 -1;03535 -1;03717 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00609 P001.0478;01540 P002.0776;01790 P002.0769;02805 P002.0817;03355 P002.0771;02944 P002.0820;03479 P002.0773;03535 P002.0813;03717 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00605 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1698329) 67108864, degreeTerms% "00605 1;00608 -1;01671 -1;01790 -1;03028 -1;03355 -1;03069 -1;03479 -1;03608 -1;03717 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00608 P001.0478;01671 P002.0768;01790 P002.0769;03028 P002.0821;03355 P002.0771;03069 P002.0772;03479 P002.0773;03608 P002.0822;03717 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00605 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1996137) 33554432, degreeTerms% "00605 1;00607 -1;02042 -1;02805 -1;03028 -1;03355 -1;03098 -1;03535 -1;03608 -1;03717 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00607 P001.0478;02042 P002.0780;02805 P002.0817;03028 P002.0821;03355 P002.0771;03098 P002.0781;03535 P002.0813;03608 P002.0822;03717 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00605 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1910145) 67108864, degreeTerms% "00605 1;00606 -1;02253 -1;02944 -1;03069 -1;03479 -1;03098 -1;03535 -1;03608 -1;03717 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00606 P001.0478;02253 P002.0814;02944 P002.0820;03069 P002.0772;03479 P002.0773;03098 P002.0781;03535 P002.0813;03608 P002.0822;03717 P002.0775"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01535 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (245147) 67108864, degreeTerms% "01535 1;01540 -1;04155 -1;04399 -1;05692 -1;06861 -1;05746 -1;06915 -1;08483 -1;09407 -1;07361 -1;07987 -1;10116 -1;10798 -1;10144 -1;10831 -1;11346 -1;11686 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01540 P002.0776;04155 P002.0782;04399 P002.0783;05692 P002.0823;06861 P002.0785;05746 P002.0824;06915 P002.0787;08483 P002.0815;09407 P002.0789;07361 P002.0790;07987 P002.0791;10116 P002.0792;10798 P002.0793;10144 P002.0825;10831 P002.0826;11346 P002.0796;11686 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01535 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (130055) 67108864, degreeTerms% "01535 1;01539 -1;04278 -1;04399 -1;06465 -1;06861 -1;06514 -1;06915 -1;09223 -1;09407 -1;07684 -1;07987 -1;10480 -1;10798 -1;10585 -1;10831 -1;11531 -1;11686 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01539 P002.0776;04278 P002.0798;04399 P002.0783;06465 P002.0799;06861 P002.0785;06514 P002.0800;06915 P002.0787;09223 P002.0801;09407 P002.0789;07684 P002.0802;07987 P002.0791;10480 P002.0803;10798 P002.0793;10585 P002.0804;10831 P002.0826;11531 P002.0805;11686 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01535 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-249069) 67108864, degreeTerms% "01535 1;01538 -1;05219 -1;05692 -1;06465 -1;06861 -1;08343 -1;08483 -1;09223 -1;09407 -1;09861 -1;10116 -1;10480 -1;10798 -1;11121 -1;11346 -1;11531 -1;11686 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01538 P002.0776;05219 P002.0807;05692 P002.0823;06465 P002.0799;06861 P002.0785;08343 P002.0808;08483 P002.0815;09223 P002.0801;09407 P002.0789;09861 P002.0809;10116 P002.0792;10480 P002.0803;10798 P002.0793;11121 P002.0810;11346 P002.0796;11531 P002.0805;11686 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01535 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-637375) 33554432, degreeTerms% "01535 1;01537 -1;05310 -1;05746 -1;06514 -1;06915 -1;08343 -1;08483 -1;09223 -1;09407 -1;09952 -1;10144 -1;10585 -1;10831 -1;11121 -1;11346 -1;11531 -1;11686 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01537 P002.0776;05310 P002.0816;05746 P002.0824;06514 P002.0800;06915 P002.0787;08343 P002.0808;08483 P002.0815;09223 P002.0801;09407 P002.0789;09952 P002.0812;10144 P002.0825;10585 P002.0804;10831 P002.0826;11121 P002.0810;11346 P002.0796;11531 P002.0805;11686 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01535 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1555691) 67108864, degreeTerms% "01535 1;01536 -1;07161 -1;07361 -1;07684 -1;07987 -1;09861 -1;10116 -1;10480 -1;10798 -1;09952 -1;10144 -1;10585 -1;10831 -1;11121 -1;11346 -1;11531 -1;11686 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01536 P002.0776;07161 P002.0811;07361 P002.0790;07684 P002.0802;07987 P002.0791;09861 P002.0809;10116 P002.0792;10480 P002.0803;10798 P002.0793;09952 P002.0812;10144 P002.0825;10585 P002.0804;10831 P002.0826;11121 P002.0810;11346 P002.0796;11531 P002.0805;11686 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04150 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (343235) 67108864, degreeTerms% "04150 1;04155 -1;16005 -1;16079 -1;16376 -1;16648 -1;16384 -1;16656 -1;17720 -1;17902 -1;16846 -2;17218 -2;18353 -2;18802 -2;18358 -2;18808 -2;19308 -2;19861 -2;19931 -1;19986 -1;20331 -1;20617 -1;20338 -1;20625 -1;20733 -1;20791 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04155 P002.0782;16005 P005.1771;16079 P005.1772;16376 P005.1837;16648 P005.1774;16384 P005.1838;16656 P005.1776;17720 P005.1833;17902 P005.1778;16846 P005.1779;17218 P005.1780;18353 P005.1781;18802 P005.1782;18358 P005.1839;18808 P005.1840;19308 P005.1785;19861 P005.1786;16846 P005.1787;17218 P005.1788;18353 P005.1789;18802 P005.1790;18358 P005.1841;18808 P005.1842;19308 P005.1793;19861 P005.1794;19931 P005.1843;19986 P005.1844;20331 P005.1797;20617 P005.1798;20338 P005.1799;20625 P005.1800;20733 P005.1801;20791 P005.1802"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04150 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-789613) 67108864, degreeTerms% "04150 1;04154 -1;16051 -1;16079 -1;16587 -1;16648 -1;16594 -1;16656 -1;17873 -1;17902 -1;17148 -2;17218 -2;18746 -2;18802 -2;18763 -2;18808 -2;19810 -2;19861 -2;19965 -1;19986 -1;20559 -1;20617 -1;20567 -1;20625 -1;20764 -1;20791 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04154 P002.0782;16051 P005.1803;16079 P005.1772;16587 P005.1804;16648 P005.1774;16594 P005.1805;16656 P005.1776;17873 P005.1806;17902 P005.1778;17148 P005.1807;17218 P005.1780;18746 P005.1808;18802 P005.1782;18763 P005.1809;18808 P005.1840;19810 P005.1810;19861 P005.1786;17148 P005.1811;17218 P005.1788;18746 P005.1812;18802 P005.1790;18763 P005.1813;18808 P005.1842;19810 P005.1814;19861 P005.1794;19965 P005.1815;19986 P005.1844;20559 P005.1816;20617 P005.1798;20567 P005.1817;20625 P005.1800;20764 P005.1818;20791 P005.1802"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04150 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1069963) 67108864, degreeTerms% "04150 1;04153 -1;16304 -1;16376 -1;16587 -1;16648 -1;17698 -1;17720 -1;17873 -1;17902 -1;18307 -2;18353 -2;18746 -2;18802 -2;19266 -2;19308 -2;19810 -2;19861 -2;20283 -1;20331 -1;20559 -1;20617 -1;20696 -1;20733 -1;20764 -1;20791 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04153 P002.0782;16304 P005.1820;16376 P005.1837;16587 P005.1804;16648 P005.1774;17698 P005.1821;17720 P005.1833;17873 P005.1806;17902 P005.1778;18307 P005.1822;18353 P005.1781;18746 P005.1808;18802 P005.1782;19266 P005.1823;19308 P005.1785;19810 P005.1810;19861 P005.1786;18307 P005.1824;18353 P005.1789;18746 P005.1812;18802 P005.1790;19266 P005.1825;19308 P005.1793;19810 P005.1814;19861 P005.1794;20283 P005.1826;20331 P005.1797;20559 P005.1816;20617 P005.1798;20696 P005.1827;20733 P005.1801;20764 P005.1818;20791 P005.1802"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04150 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-233339) 67108864, degreeTerms% "04150 1;04152 -1;16317 -1;16384 -1;16594 -1;16656 -1;17698 -1;17720 -1;17873 -1;17902 -1;18322 -2;18358 -2;18763 -2;18808 -2;19266 -2;19308 -2;19810 -2;19861 -2;20290 -1;20338 -1;20567 -1;20625 -1;20696 -1;20733 -1;20764 -1;20791 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04152 P002.0782;16317 P005.1834;16384 P005.1838;16594 P005.1805;16656 P005.1776;17698 P005.1821;17720 P005.1833;17873 P005.1806;17902 P005.1778;18322 P005.1830;18358 P005.1839;18763 P005.1809;18808 P005.1840;19266 P005.1823;19308 P005.1785;19810 P005.1810;19861 P005.1786;18322 P005.1835;18358 P005.1841;18763 P005.1813;18808 P005.1842;19266 P005.1825;19308 P005.1793;19810 P005.1814;19861 P005.1794;20290 P005.1832;20338 P005.1799;20567 P005.1817;20625 P005.1800;20696 P005.1827;20733 P005.1801;20764 P005.1818;20791 P005.1802"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.DegreeTransfer.Extensions.x4_127_3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04150 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (692757) 67108864, degreeTerms% "04150 1;04151 -1;16802 -1;16846 -1;17148 -1;17218 -1;18307 -1;18353 -1;18746 -1;18802 -1;18322 -1;18358 -1;18763 -1;18808 -1;19266 -1;19308 -1;19810 -1;19861 -1;19915 -1;19931 -1;19965 -1;19986 -1;20283 -1;20331 -1;20559 -1;20617 -1;20290 -1;20338 -1;20567 -1;20625 -1;20696 -1;20733 -1;20764 -1;20791 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04151 P005.1828;16802 P005.1829;16846 P005.1779;17148 P005.1807;17218 P005.1780;18307 P005.1822;18353 P005.1781;18746 P005.1808;18802 P005.1782;18322 P005.1830;18358 P005.1839;18763 P005.1809;18808 P005.1840;19266 P005.1823;19308 P005.1785;19810 P005.1810;19861 P005.1786;19915 P005.1831;19931 P005.1843;19965 P005.1815;19986 P005.1844;20283 P005.1826;20331 P005.1797;20559 P005.1816;20617 P005.1798;20290 P005.1832;20338 P005.1799;20567 P005.1817;20625 P005.1800;20696 P005.1827;20733 P005.1801;20764 P005.1818;20791 P005.1802"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (692757) 67108864, degreeTerms% "04150 1;04151 -1;16802 -1;16846 -1;17148 -1;17218 -1;18307 -1;18353 -1;18746 -1;18802 -1;18322 -1;18358 -1;18763 -1;18808 -1;19266 -1;19308 -1;19810 -1;19861 -1;19915 -1;19931 -1;19965 -1;19986 -1;20283 -1;20331 -1;20559 -1;20617 -1;20290 -1;20338 -1;20567 -1;20625 -1;20696 -1;20733 -1;20764 -1;20791 -1"⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02656
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02672

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00630 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2689067) 33554432, degreeTerms% "00630 1;00633 -1;01556 -1;01806 -1;02839 -2;03392 -2;03547 -1;03729 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00633 P001.0478;01556 P002.0776;01806 P002.0769;02839 P002.0817;03392 P002.0771;02839 P002.0820;03392 P002.0773;03547 P002.0813;03729 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00630 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4969211) 67108864, degreeTerms% "00630 1;00632 -1;01688 -1;01806 -1;03048 -2;03392 -2;03626 -1;03729 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00632 P001.0478;01688 P002.0768;01806 P002.0769;03048 P002.0770;03392 P002.0771;03048 P002.0772;03392 P002.0773;03626 P002.0774;03729 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[2, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00630 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3474935) 67108864, degreeTerms% "00630 1;00631 -1;02121 -1;02839 -1;03048 -1;03392 -1;03156 -1;03547 -1;03626 -1;03729 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00631 P001.0604;02121 P002.0780;02839 P002.0817;03048 P002.0770;03392 P002.0771;03156 P002.0781;03547 P002.0813;03626 P002.0774;03729 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-3474935) 67108864, degreeTerms% "00630 1;00631 -1;02121 -1;02839 -1;03048 -1;03392 -1;03156 -1;03547 -1;03626 -1;03729 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01552 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1233) 524288, degreeTerms% "01552 1;01556 -1;04160 -1;04405 -1;05704 -2;06874 -2;08488 -1;09412 -1;07366 -1;07993 -1;10123 -2;10805 -2;11352 -1;11692 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01556 P002.0776;04160 P002.0782;04405 P002.0783;05704 P002.0823;06874 P002.0785;05704 P002.0824;06874 P002.0787;08488 P002.0815;09412 P002.0789;07366 P002.0790;07993 P002.0791;10123 P002.0827;10805 P002.0828;10123 P002.0825;10805 P002.0826;11352 P002.0796;11692 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01552 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (337927) 67108864, degreeTerms% "01552 1;01555 -1;04284 -1;04405 -1;06472 -2;06874 -2;09229 -1;09412 -1;07690 -1;07993 -1;10494 -2;10805 -2;11537 -1;11692 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01555 P002.0776;04284 P002.0798;04405 P002.0783;06472 P002.0799;06874 P002.0785;06472 P002.0800;06874 P002.0787;09229 P002.0801;09412 P002.0789;07690 P002.0802;07993 P002.0791;10494 P002.0803;10805 P002.0828;10494 P002.0804;10805 P002.0826;11537 P002.0805;11692 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01552 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-67451) 8388608, degreeTerms% "01552 1;01554 -1;05233 -1;05704 -1;06472 -1;06874 -1;08349 -1;08488 -1;09229 -1;09412 -1;09875 -1;10123 -1;10494 -1;10805 -1;11127 -1;11352 -1;11537 -1;11692 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01554 P002.0806;05233 P002.0807;05704 P002.0823;06472 P002.0799;06874 P002.0785;08349 P002.0808;08488 P002.0815;09229 P002.0801;09412 P002.0789;09875 P002.0809;10123 P002.0827;10494 P002.0803;10805 P002.0828;11127 P002.0810;11352 P002.0796;11537 P002.0805;11692 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-67451) 8388608, degreeTerms% "01552 1;01554 -1;05233 -1;05704 -1;06472 -1;06874 -1;08349 -1;08488 -1;09229 -1;09412 -1;09875 -1;10123 -1;10494 -1;10805 -1;11127 -1;11352 -1;11537 -1;11692 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01552 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-619859) 33554432, degreeTerms% "01552 1;01553 -1;07167 -1;07366 -1;07690 -1;07993 -1;09875 -2;10123 -2;10494 -2;10805 -2;11127 -1;11352 -1;11537 -1;11692 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01553 P002.0776;07167 P002.0811;07366 P002.0790;07690 P002.0802;07993 P002.0791;09875 P002.0809;10123 P002.0827;10494 P002.0803;10805 P002.0828;09875 P002.0812;10123 P002.0825;10494 P002.0804;10805 P002.0826;11127 P002.0810;11352 P002.0796;11537 P002.0805;11692 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04156 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1558713) 67108864, degreeTerms% "04156 1;04160 -1;16006 -1;16080 -1;16378 -2;16650 -2;17721 -1;17903 -1;16847 -2;17219 -2;18354 -4;18803 -4;19309 -2;19862 -2;19932 -1;19987 -1;20332 -2;20618 -2;20734 -1;20792 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04160 P002.0782;16006 P005.1771;16080 P005.1772;16378 P005.1837;16650 P005.1774;16378 P005.1838;16650 P005.1776;17721 P005.1833;17903 P005.1778;16847 P005.1779;17219 P005.1780;18354 P005.1845;18803 P005.1846;18354 P005.1839;18803 P005.1840;19309 P005.1785;19862 P005.1786;16847 P005.1787;17219 P005.1788;18354 P005.1847;18803 P005.1848;18354 P005.1841;18803 P005.1842;19309 P005.1793;19862 P005.1794;19932 P005.1843;19987 P005.1844;20332 P005.1797;20618 P005.1798;20332 P005.1799;20618 P005.1800;20734 P005.1801;20792 P005.1802"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04156 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (20191) 33554432, degreeTerms% "04156 1;04159 -1;16052 -1;16080 -1;16588 -2;16650 -2;17874 -1;17903 -1;17149 -2;17219 -2;18748 -4;18803 -4;19811 -2;19862 -2;19966 -1;19987 -1;20560 -2;20618 -2;20765 -1;20792 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04159 P002.0782;16052 P005.1803;16080 P005.1772;16588 P005.1804;16650 P005.1774;16588 P005.1805;16650 P005.1776;17874 P005.1806;17903 P005.1778;17149 P005.1807;17219 P005.1780;18748 P005.1808;18803 P005.1846;18748 P005.1809;18803 P005.1840;19811 P005.1810;19862 P005.1786;17149 P005.1811;17219 P005.1788;18748 P005.1812;18803 P005.1848;18748 P005.1813;18803 P005.1842;19811 P005.1814;19862 P005.1794;19966 P005.1815;19987 P005.1844;20560 P005.1816;20618 P005.1798;20560 P005.1817;20618 P005.1800;20765 P005.1818;20792 P005.1802"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04156 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (200467) 33554432, degreeTerms% "04156 1;04158 -1;16306 -1;16378 -1;16588 -1;16650 -1;17699 -1;17721 -1;17874 -1;17903 -1;18309 -2;18354 -2;18748 -2;18803 -2;19267 -2;19309 -2;19811 -2;19862 -2;20284 -1;20332 -1;20560 -1;20618 -1;20697 -1;20734 -1;20765 -1;20792 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04158 P005.1819;16306 P005.1820;16378 P005.1837;16588 P005.1804;16650 P005.1774;17699 P005.1821;17721 P005.1833;17874 P005.1806;17903 P005.1778;18309 P005.1822;18354 P005.1845;18748 P005.1808;18803 P005.1846;19267 P005.1823;19309 P005.1785;19811 P005.1810;19862 P005.1786;18309 P005.1824;18354 P005.1847;18748 P005.1812;18803 P005.1848;19267 P005.1825;19309 P005.1793;19811 P005.1814;19862 P005.1794;20284 P005.1826;20332 P005.1797;20560 P005.1816;20618 P005.1798;20697 P005.1827;20734 P005.1801;20765 P005.1818;20792 P005.1802"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def row12 : WeightedRow := ⟨mkRat (200467) 33554432, degreeTerms% "04156 1;04158 -1;16306 -1;16378 -1;16588 -1;16650 -1;17699 -1;17721 -1;17874 -1;17903 -1;18309 -2;18354 -2;18748 -2;18803 -2;19267 -2;19309 -2;19811 -2;19862 -2;20284 -1;20332 -1;20560 -1;20618 -1;20697 -1;20734 -1;20765 -1;20792 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04156 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-524245) 33554432, degreeTerms% "04156 1;04157 -1;16803 -1;16847 -1;17149 -1;17219 -1;18309 -2;18354 -2;18748 -2;18803 -2;19267 -1;19309 -1;19811 -1;19862 -1;19916 -1;19932 -1;19966 -1;19987 -1;20284 -2;20332 -2;20560 -2;20618 -2;20697 -1;20734 -1;20765 -1;20792 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04157 P005.1828;16803 P005.1829;16847 P005.1779;17149 P005.1807;17219 P005.1780;18309 P005.1822;18354 P005.1845;18748 P005.1808;18803 P005.1846;18309 P005.1830;18354 P005.1839;18748 P005.1809;18803 P005.1840;19267 P005.1823;19309 P005.1785;19811 P005.1810;19862 P005.1786;19916 P005.1831;19932 P005.1843;19966 P005.1815;19987 P005.1844;20284 P005.1826;20332 P005.1797;20560 P005.1816;20618 P005.1798;20284 P005.1832;20332 P005.1799;20560 P005.1817;20618 P005.1800;20697 P005.1827;20734 P005.1801;20765 P005.1818;20792 P005.1802"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-524245) 33554432, degreeTerms% "04156 1;04157 -1;16803 -1;16847 -1;17149 -1;17219 -1;18309 -2;18354 -2;18748 -2;18803 -2;19267 -1;19309 -1;19811 -1;19862 -1;19916 -1;19932 -1;19966 -1;19987 -1;20284 -2;20332 -2;20560 -2;20618 -2;20697 -1;20734 -1;20765 -1;20792 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01572 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1288003) 67108864, degreeTerms% "01572 1;01577 -1;04167 -1;04411 -1;05718 -1;06881 -1;05758 -1;06921 -1;08499 -1;09418 -1;07342 -1;07961 -1;10123 -1;10805 -1;10149 -1;10836 -1;11359 -1;11699 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01577 P002.0776;04167 P002.0782;04411 P002.0783;05718 P002.0823;06881 P002.0785;05758 P002.0824;06921 P002.0787;08499 P002.0815;09418 P002.0789;07342 P002.0790;07961 P002.0791;10123 P002.0792;10805 P002.0793;10149 P002.0794;10836 P002.0795;11359 P002.0796;11699 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows02672
end
end
