module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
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
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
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
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P009
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P010
public import ENReplay.Keys.P017

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02752

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04191 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1731013) 67108864, degreeTerms% "04191 1;04195 -1;16324 -1;16392 -1;16602 -1;16663 -1;17712 -1;17728 -1;17884 -1;17911 -1;18318 -1;18361 -1;18759 -1;18812 -1;19279 -1;19321 -1;19825 -1;19876 -1;18329 -1;18366 -1;18772 -1;18818 -1;19283 -1;19325 -1;19830 -1;19881 -1;20301 -1;20349 -1;20580 -1;20638 -1;20709 -1;20746 -1;20776 -1;20803 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04195 P002.0782;16324 P005.1820;16392 P005.1773;16602 P005.1804;16663 P005.1774;17712 P005.1821;17728 P005.1833;17884 P005.1806;17911 P005.1778;18318 P005.1822;18361 P005.1781;18759 P005.1808;18812 P005.1782;19279 P005.1823;19321 P005.1785;19825 P005.1810;19876 P005.1786;18329 P005.1824;18366 P005.1789;18772 P005.1812;18818 P005.1790;19283 P005.1825;19325 P005.1793;19830 P005.1814;19881 P005.1794;20301 P005.1826;20349 P005.1797;20580 P005.1816;20638 P005.1798;20709 P005.1827;20746 P005.1801;20776 P005.1818;20803 P005.1802"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04191 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (618255) 33554432, degreeTerms% "04191 1;04194 -1;16326 -1;16393 -1;16604 -1;16664 -1;17712 -1;17728 -1;17884 -1;17911 -1;18319 -1;18362 -1;18760 -1;18813 -1;19279 -1;19321 -1;19825 -1;19876 -1;18330 -1;18367 -1;18773 -1;18819 -1;19283 -1;19325 -1;19830 -1;19881 -1;20302 -1;20350 -1;20581 -1;20639 -1;20709 -1;20746 -1;20776 -1;20803 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04194 P002.0782;16326 P005.1834;16393 P005.1775;16604 P005.1805;16664 P005.1776;17712 P005.1821;17728 P005.1833;17884 P005.1806;17911 P005.1778;18319 P005.1830;18362 P005.1783;18760 P005.1809;18813 P005.1784;19279 P005.1823;19321 P005.1785;19825 P005.1810;19876 P005.1786;18330 P005.1835;18367 P005.1791;18773 P005.1813;18819 P005.1792;19283 P005.1825;19325 P005.1793;19830 P005.1814;19881 P005.1794;20302 P005.1832;20350 P005.1799;20581 P005.1817;20639 P005.1800;20709 P005.1827;20746 P005.1801;20776 P005.1818;20803 P005.1802"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.DegreeTransfer.Extensions.x4_127_3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04191 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (722943) 33554432, degreeTerms% "04191 1;04193 -1;16800 -1;16844 -1;17146 -1;17216 -1;18318 -1;18361 -1;18759 -1;18812 -1;18319 -1;18362 -1;18760 -1;18813 -1;19279 -1;19321 -1;19825 -1;19876 -1;19912 -1;19934 -1;19962 -1;19990 -1;20301 -1;20349 -1;20580 -1;20638 -1;20302 -1;20350 -1;20581 -1;20639 -1;20709 -1;20746 -1;20776 -1;20803 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04193 P002.0782;16800 P005.1829;16844 P005.1779;17146 P005.1807;17216 P005.1780;18318 P005.1822;18361 P005.1781;18759 P005.1808;18812 P005.1782;18319 P005.1830;18362 P005.1783;18760 P005.1809;18813 P005.1784;19279 P005.1823;19321 P005.1785;19825 P005.1810;19876 P005.1786;19912 P005.1831;19934 P005.1795;19962 P005.1815;19990 P005.1796;20301 P005.1826;20349 P005.1797;20580 P005.1816;20638 P005.1798;20302 P005.1832;20350 P005.1799;20581 P005.1817;20639 P005.1800;20709 P005.1827;20746 P005.1801;20776 P005.1818;20803 P005.1802"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04191 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1607) 8388608, degreeTerms% "04191 1;04192 -1;16809 -1;16853 -1;17157 -1;17227 -1;18329 -1;18366 -1;18772 -1;18818 -1;18330 -1;18367 -1;18773 -1;18819 -1;19283 -1;19325 -1;19830 -1;19881 -1;19912 -1;19934 -1;19962 -1;19990 -1;20301 -1;20349 -1;20580 -1;20638 -1;20302 -1;20350 -1;20581 -1;20639 -1;20709 -1;20746 -1;20776 -1;20803 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04192 P002.0782;16809 P005.1836;16853 P005.1787;17157 P005.1811;17227 P005.1788;18329 P005.1824;18366 P005.1789;18772 P005.1812;18818 P005.1790;18330 P005.1835;18367 P005.1791;18773 P005.1813;18819 P005.1792;19283 P005.1825;19325 P005.1793;19830 P005.1814;19881 P005.1794;19912 P005.1831;19934 P005.1795;19962 P005.1815;19990 P005.1796;20301 P005.1826;20349 P005.1797;20580 P005.1816;20638 P005.1798;20302 P005.1832;20350 P005.1799;20581 P005.1817;20639 P005.1800;20709 P005.1827;20746 P005.1801;20776 P005.1818;20803 P005.1802"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.DegreeTransfer.Extensions.x4_127_5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00591 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-955703) 33554432, degreeTerms% "00591 1;00594 -1;01677 -1;01785 -1;03033 -1;03349 -1;03075 -1;03474 -1;03615 -1;03711 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00594 P001.0478;01677 P002.0768;01785 P002.0769;03033 P002.0770;03349 P002.0771;03075 P002.0772;03474 P002.0773;03615 P002.0822;03711 P002.0834"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00591 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-325723) 16777216, degreeTerms% "00591 1;00604 -1;01534 -1;01785 -1;02794 -1;03349 -1;02933 -1;03474 -1;03522 -1;03711 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00604 P001.0478;01534 P002.0776;01785 P002.0769;02794 P002.0817;03349 P002.0771;02933 P002.0820;03474 P002.0773;03522 P002.0835;03711 P002.0834"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00591 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1498929) 67108864, degreeTerms% "00591 1;00593 -1;02037 -1;03033 -1;02794 -1;03349 -1;03094 -1;03615 -1;03522 -1;03711 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00593 P001.0478;02037 P002.0780;02794 P002.0817;03033 P002.0770;03349 P002.0771;03094 P002.0781;03522 P002.0835;03615 P002.0822;03711 P002.0834"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00591 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-910081) 8388608, degreeTerms% "00591 1;00592 -1;02248 -1;03075 -1;02933 -1;03474 -1;03094 -1;03615 -1;03522 -1;03711 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00592 P001.0478;02248 P002.0814;02933 P002.0820;03075 P002.0772;03474 P002.0773;03094 P002.0781;03522 P002.0835;03615 P002.0822;03711 P002.0834"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01672 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-290615) 33554432, degreeTerms% "01672 1;01677 -1;04203 -1;04441 -1;05801 -1;06972 -1;05815 -1;06998 -1;08527 -1;09474 -1;07390 -1;08047 -1;10184 -1;10897 -1;10210 -1;10923 -1;11474 -1;11755 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01677 P002.0776;04203 P002.0782;04441 P002.0783;05801 P002.0784;06972 P002.0785;05815 P002.0786;06998 P002.0787;08527 P002.0815;09474 P002.0789;07390 P002.0790;08047 P002.0791;10184 P002.0792;10897 P002.0793;10210 P002.0794;10923 P002.0795;11474 P002.0796;11755 P005.1851"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01672 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-470143) 33554432, degreeTerms% "01672 1;01676 -1;04277 -1;04441 -1;06591 -1;06972 -1;06640 -1;06998 -1;09324 -1;09474 -1;07683 -1;08047 -1;10662 -1;10897 -1;10690 -1;10923 -1;11600 -1;11755 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01676 P002.0776;04277 P002.0818;04441 P002.0783;06591 P002.0799;06972 P002.0785;06640 P002.0800;06998 P002.0787;09324 P002.0801;09474 P002.0789;07683 P002.0819;08047 P002.0791;10662 P002.0803;10897 P002.0793;10690 P002.0804;10923 P002.0795;11600 P005.1852;11755 P005.1851"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01672 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (93693) 33554432, degreeTerms% "01672 1;01675 -1;05373 -1;05801 -1;06591 -1;06972 -1;08444 -1;08527 -1;09324 -1;09474 -1;09987 -1;10184 -1;10662 -1;10897 -1;11249 -1;11474 -1;11600 -1;11755 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01675 P002.0776;05373 P002.0807;05801 P002.0784;06591 P002.0799;06972 P002.0785;08444 P002.0808;08527 P002.0815;09324 P002.0801;09474 P002.0789;09987 P002.0809;10184 P002.0792;10662 P002.0803;10897 P002.0793;11249 P002.0810;11474 P002.0796;11600 P005.1852;11755 P005.1851"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01672 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1153) 2097152, degreeTerms% "01672 1;01674 -1;05408 -1;05815 -1;06640 -1;06998 -1;08444 -1;08527 -1;09324 -1;09474 -1;10015 -1;10210 -1;10690 -1;10923 -1;11249 -1;11474 -1;11600 -1;11755 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01674 P002.0776;05408 P002.0816;05815 P002.0786;06640 P002.0800;06998 P002.0787;08444 P002.0808;08527 P002.0815;09324 P002.0801;09474 P002.0789;10015 P002.0812;10210 P002.0794;10690 P002.0804;10923 P002.0795;11249 P002.0810;11474 P002.0796;11600 P005.1852;11755 P005.1851"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01672 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-717405) 33554432, degreeTerms% "01672 1;01673 -1;07195 -1;07390 -1;07683 -1;08047 -1;09987 -1;10184 -1;10662 -1;10897 -1;10015 -1;10210 -1;10690 -1;10923 -1;11249 -1;11474 -1;11600 -1;11755 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01673 P002.0776;07195 P002.0811;07390 P002.0790;07683 P002.0819;08047 P002.0791;09987 P002.0809;10184 P002.0792;10662 P002.0803;10897 P002.0793;10015 P002.0812;10210 P002.0794;10690 P002.0804;10923 P002.0795;11249 P002.0810;11474 P002.0796;11600 P005.1852;11755 P005.1851"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04198 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (739) 262144, degreeTerms% "04198 1;04203 -1;16013 -1;16087 -1;16394 -1;16666 -1;16396 -1;16670 -1;17729 -1;17914 -1;16855 -2;17232 -2;18368 -2;18823 -2;18372 -2;18827 -2;19333 -2;19893 -2;19937 -1;19995 -1;20359 -1;20653 -1;20361 -1;20655 -1;20755 -1;20804 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04203 P002.0782;16013 P005.1771;16087 P005.1772;16394 P005.1773;16666 P005.1774;16396 P005.1775;16670 P005.1776;17729 P005.1833;17914 P005.1778;16855 P005.1779;17232 P005.1780;18368 P005.1781;18823 P005.1782;18372 P005.1783;18827 P005.1784;19333 P005.1785;19893 P005.1786;16855 P005.1787;17232 P005.1788;18368 P005.1789;18823 P005.1790;18372 P005.1791;18827 P005.1792;19333 P005.1793;19893 P005.1794;19937 P005.1795;19995 P005.1796;20359 P005.1797;20653 P005.1798;20361 P005.1799;20655 P005.1800;20755 P005.1801;20804 P005.1802"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04198 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1053883) 67108864, degreeTerms% "04198 1;04202 -1;16061 -1;16087 -1;16606 -1;16666 -1;16613 -1;16670 -1;17889 -1;17914 -1;17162 -2;17232 -2;18781 -2;18823 -2;18785 -2;18827 -2;19842 -2;19893 -2;19974 -1;19995 -1;20595 -1;20653 -1;20597 -1;20655 -1;20777 -1;20804 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04202 P002.0782;16061 P005.1803;16087 P005.1772;16606 P005.1804;16666 P005.1774;16613 P005.1805;16670 P005.1776;17889 P005.1806;17914 P005.1778;17162 P005.1807;17232 P005.1780;18781 P005.1808;18823 P005.1782;18785 P005.1809;18827 P005.1784;19842 P005.1810;19893 P005.1786;17162 P005.1811;17232 P005.1788;18781 P005.1812;18823 P005.1790;18785 P005.1813;18827 P005.1792;19842 P005.1814;19893 P005.1794;19974 P005.1815;19995 P005.1796;20595 P005.1816;20653 P005.1798;20597 P005.1817;20655 P005.1800;20777 P005.1818;20804 P005.1802"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04198 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-31307) 67108864, degreeTerms% "04198 1;04201 -1;16327 -1;16394 -1;16606 -1;16666 -1;17714 -1;17729 -1;17889 -1;17914 -1;18333 -2;18368 -2;18781 -2;18823 -2;19291 -2;19333 -2;19842 -2;19893 -2;20311 -1;20359 -1;20595 -1;20653 -1;20718 -1;20755 -1;20777 -1;20804 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04201 P002.0782;16327 P005.1820;16394 P005.1773;16606 P005.1804;16666 P005.1774;17714 P005.1821;17729 P005.1833;17889 P005.1806;17914 P005.1778;18333 P005.1822;18368 P005.1781;18781 P005.1808;18823 P005.1782;19291 P005.1823;19333 P005.1785;19842 P005.1810;19893 P005.1786;18333 P005.1824;18368 P005.1789;18781 P005.1812;18823 P005.1790;19291 P005.1825;19333 P005.1793;19842 P005.1814;19893 P005.1794;20311 P005.1826;20359 P005.1797;20595 P005.1816;20653 P005.1798;20718 P005.1827;20755 P005.1801;20777 P005.1818;20804 P005.1802"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02752
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02768

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04198 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-345825) 33554432, degreeTerms% "04198 1;04200 -1;16332 -1;16396 -1;16613 -1;16670 -1;17714 -1;17729 -1;17889 -1;17914 -1;18337 -2;18372 -2;18785 -2;18827 -2;19291 -2;19333 -2;19842 -2;19893 -2;20313 -1;20361 -1;20597 -1;20655 -1;20718 -1;20755 -1;20777 -1;20804 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04200 P002.0782;16332 P005.1834;16396 P005.1775;16613 P005.1805;16670 P005.1776;17714 P005.1821;17729 P005.1833;17889 P005.1806;17914 P005.1778;18337 P005.1830;18372 P005.1783;18785 P005.1809;18827 P005.1784;19291 P005.1823;19333 P005.1785;19842 P005.1810;19893 P005.1786;18337 P005.1835;18372 P005.1791;18785 P005.1813;18827 P005.1792;19291 P005.1825;19333 P005.1793;19842 P005.1814;19893 P005.1794;20313 P005.1832;20361 P005.1799;20597 P005.1817;20655 P005.1800;20718 P005.1827;20755 P005.1801;20777 P005.1818;20804 P005.1802"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.DegreeTransfer.Extensions.x4_127_3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04198 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (350761) 67108864, degreeTerms% "04198 1;04199 -1;16811 -1;16855 -1;17162 -1;17232 -1;18333 -1;18368 -1;18781 -1;18823 -1;18337 -1;18372 -1;18785 -1;18827 -1;19291 -1;19333 -1;19842 -1;19893 -1;19920 -1;19937 -1;19974 -1;19995 -1;20311 -1;20359 -1;20595 -1;20653 -1;20313 -1;20361 -1;20597 -1;20655 -1;20718 -1;20755 -1;20777 -1;20804 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04199 P005.1828;16811 P005.1829;16855 P005.1779;17162 P005.1807;17232 P005.1780;18333 P005.1822;18368 P005.1781;18781 P005.1808;18823 P005.1782;18337 P005.1830;18372 P005.1783;18785 P005.1809;18827 P005.1784;19291 P005.1823;19333 P005.1785;19842 P005.1810;19893 P005.1786;19920 P005.1831;19937 P005.1795;19974 P005.1815;19995 P005.1796;20311 P005.1826;20359 P005.1797;20595 P005.1816;20653 P005.1798;20313 P005.1832;20361 P005.1799;20597 P005.1817;20655 P005.1800;20718 P005.1827;20755 P005.1801;20777 P005.1818;20804 P005.1802"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def row2 : WeightedRow := ⟨mkRat (350761) 67108864, degreeTerms% "04198 1;04199 -1;16811 -1;16855 -1;17162 -1;17232 -1;18333 -1;18368 -1;18781 -1;18823 -1;18337 -1;18372 -1;18785 -1;18827 -1;19291 -1;19333 -1;19842 -1;19893 -1;19920 -1;19937 -1;19974 -1;19995 -1;20311 -1;20359 -1;20595 -1;20653 -1;20313 -1;20361 -1;20597 -1;20655 -1;20718 -1;20755 -1;20777 -1;20804 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00620 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-4225951) 67108864, degreeTerms% "00620 1;00622 -1;01693 -1;01801 -1;03054 -2;03386 -2;03631 -1;03724 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00622 P001.0478;01693 P002.0768;01801 P002.0769;03054 P002.0770;03386 P002.0771;03054 P002.0772;03386 P002.0773;03631 P002.0774;03724 P002.0834"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00620 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-275115) 16777216, degreeTerms% "00620 1;00629 -1;01551 -1;01801 -1;02828 -2;03386 -2;03538 -1;03724 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00629 P001.0478;01551 P002.0776;01801 P002.0769;02828 P002.0817;03386 P002.0771;02828 P002.0820;03386 P002.0773;03538 P002.0835;03724 P002.0834"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00620 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-658463) 67108864, degreeTerms% "00620 1;00621 -1;02116 -1;03054 -1;02828 -1;03386 -1;03152 -1;03631 -1;03538 -1;03724 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00621 P001.0604;02116 P002.0780;02828 P002.0817;03054 P002.0770;03386 P002.0771;03152 P002.0781;03538 P002.0835;03631 P002.0774;03724 P002.0834"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-658463) 67108864, degreeTerms% "00620 1;00621 -1;02116 -1;03054 -1;02828 -1;03386 -1;03152 -1;03631 -1;03538 -1;03724 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01689 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-494837) 16777216, degreeTerms% "01689 1;01693 -1;04208 -1;04447 -1;05808 -2;06985 -2;08533 -1;09480 -1;07395 -1;08053 -1;10191 -2;10904 -2;11480 -1;11760 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01693 P002.0776;04208 P002.0782;04447 P002.0783;05808 P002.0784;06985 P002.0785;05808 P002.0786;06985 P002.0787;08533 P002.0788;09480 P002.0789;07395 P002.0790;08053 P002.0791;10191 P002.0792;10904 P002.0793;10191 P002.0794;10904 P002.0795;11480 P002.0796;11760 P005.1851"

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
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01689 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-86857) 67108864, degreeTerms% "01689 1;01692 -1;04283 -1;04447 -1;06605 -2;06985 -2;09330 -1;09480 -1;07689 -1;08053 -1;10669 -2;10904 -2;11605 -1;11760 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01692 P002.0776;04283 P002.0818;04447 P002.0783;06605 P002.0799;06985 P002.0785;06605 P002.0800;06985 P002.0787;09330 P002.0801;09480 P002.0789;07689 P002.0819;08053 P002.0791;10669 P002.0803;10904 P002.0793;10669 P002.0804;10904 P002.0795;11605 P005.1852;11760 P005.1851"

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
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01689 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-422857) 67108864, degreeTerms% "01689 1;01691 -1;05387 -1;05808 -1;06605 -1;06985 -1;08457 -1;08533 -1;09330 -1;09480 -1;09994 -1;10191 -1;10669 -1;10904 -1;11255 -1;11480 -1;11605 -1;11760 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01691 P002.0806;05387 P002.0807;05808 P002.0784;06605 P002.0799;06985 P002.0785;08457 P002.0808;08533 P002.0788;09330 P002.0801;09480 P002.0789;09994 P002.0809;10191 P002.0792;10669 P002.0803;10904 P002.0793;11255 P002.0810;11480 P002.0796;11605 P005.1852;11760 P005.1851"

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

noncomputable def row10 : WeightedRow := ⟨mkRat (-422857) 67108864, degreeTerms% "01689 1;01691 -1;05387 -1;05808 -1;06605 -1;06985 -1;08457 -1;08533 -1;09330 -1;09480 -1;09994 -1;10191 -1;10669 -1;10904 -1;11255 -1;11480 -1;11605 -1;11760 -1"⟩

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  rowOK9 H w D hD

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01689 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1285075) 67108864, degreeTerms% "01689 1;01690 -1;07201 -1;07395 -1;07689 -1;08053 -1;09994 -2;10191 -2;10669 -2;10904 -2;11255 -1;11480 -1;11605 -1;11760 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01690 P002.0776;07201 P002.0811;07395 P002.0790;07689 P002.0819;08053 P002.0791;09994 P002.0809;10191 P002.0792;10669 P002.0803;10904 P002.0793;09994 P002.0812;10191 P002.0794;10669 P002.0804;10904 P002.0795;11255 P002.0810;11480 P002.0796;11605 P005.1852;11760 P005.1851"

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
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04204 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1495015) 67108864, degreeTerms% "04204 1;04208 -1;16014 -1;16088 -1;16395 -2;16668 -2;17730 -1;17915 -1;16856 -2;17233 -2;18369 -4;18824 -4;19334 -2;19894 -2;19938 -1;19996 -1;20360 -2;20654 -2;20756 -1;20805 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04208 P002.0782;16014 P005.1771;16088 P005.1772;16395 P005.1773;16668 P005.1774;16395 P005.1775;16668 P005.1776;17730 P005.1777;17915 P005.1778;16856 P005.1779;17233 P005.1780;18369 P005.1781;18824 P005.1782;18369 P005.1783;18824 P005.1784;19334 P005.1785;19894 P005.1786;16856 P005.1787;17233 P005.1788;18369 P005.1789;18824 P005.1790;18369 P005.1791;18824 P005.1792;19334 P005.1793;19894 P005.1794;19938 P005.1795;19996 P005.1796;20360 P005.1797;20654 P005.1798;20360 P005.1799;20654 P005.1800;20756 P005.1801;20805 P005.1802"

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
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04204 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-260615) 33554432, degreeTerms% "04204 1;04207 -1;16062 -1;16088 -1;16608 -2;16668 -2;17890 -1;17915 -1;17163 -2;17233 -2;18782 -4;18824 -4;19843 -2;19894 -2;19975 -1;19996 -1;20596 -2;20654 -2;20778 -1;20805 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04207 P002.0782;16062 P005.1803;16088 P005.1772;16608 P005.1804;16668 P005.1774;16608 P005.1805;16668 P005.1776;17890 P005.1806;17915 P005.1778;17163 P005.1807;17233 P005.1780;18782 P005.1808;18824 P005.1782;18782 P005.1809;18824 P005.1784;19843 P005.1810;19894 P005.1786;17163 P005.1811;17233 P005.1788;18782 P005.1812;18824 P005.1790;18782 P005.1813;18824 P005.1792;19843 P005.1814;19894 P005.1794;19975 P005.1815;19996 P005.1796;20596 P005.1816;20654 P005.1798;20596 P005.1817;20654 P005.1800;20778 P005.1818;20805 P005.1802"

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
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04204 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (57263) 33554432, degreeTerms% "04204 1;04206 -1;16329 -1;16395 -1;16608 -1;16668 -1;17716 -1;17730 -1;17890 -1;17915 -1;18334 -2;18369 -2;18782 -2;18824 -2;19292 -2;19334 -2;19843 -2;19894 -2;20312 -1;20360 -1;20596 -1;20654 -1;20719 -1;20756 -1;20778 -1;20805 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04206 P005.1819;16329 P005.1820;16395 P005.1773;16608 P005.1804;16668 P005.1774;17716 P005.1821;17730 P005.1777;17890 P005.1806;17915 P005.1778;18334 P005.1822;18369 P005.1781;18782 P005.1808;18824 P005.1782;19292 P005.1823;19334 P005.1785;19843 P005.1810;19894 P005.1786;18334 P005.1824;18369 P005.1789;18782 P005.1812;18824 P005.1790;19292 P005.1825;19334 P005.1793;19843 P005.1814;19894 P005.1794;20312 P005.1826;20360 P005.1797;20596 P005.1816;20654 P005.1798;20719 P005.1827;20756 P005.1801;20778 P005.1818;20805 P005.1802"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (57263) 33554432, degreeTerms% "04204 1;04206 -1;16329 -1;16395 -1;16608 -1;16668 -1;17716 -1;17730 -1;17890 -1;17915 -1;18334 -2;18369 -2;18782 -2;18824 -2;19292 -2;19334 -2;19843 -2;19894 -2;20312 -1;20360 -1;20596 -1;20654 -1;20719 -1;20756 -1;20778 -1;20805 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02768
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02784

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (1, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04204 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-123079) 67108864, degreeTerms% "04204 1;04205 -1;16812 -1;16856 -1;17163 -1;17233 -1;18334 -2;18369 -2;18782 -2;18824 -2;19292 -1;19334 -1;19843 -1;19894 -1;19921 -1;19938 -1;19975 -1;19996 -1;20312 -2;20360 -2;20596 -2;20654 -2;20719 -1;20756 -1;20778 -1;20805 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04205 P005.1828;16812 P005.1829;16856 P005.1779;17163 P005.1807;17233 P005.1780;18334 P005.1822;18369 P005.1781;18782 P005.1808;18824 P005.1782;18334 P005.1830;18369 P005.1783;18782 P005.1809;18824 P005.1784;19292 P005.1823;19334 P005.1785;19843 P005.1810;19894 P005.1786;19921 P005.1831;19938 P005.1795;19975 P005.1815;19996 P005.1796;20312 P005.1826;20360 P005.1797;20596 P005.1816;20654 P005.1798;20312 P005.1832;20360 P005.1799;20596 P005.1817;20654 P005.1800;20719 P005.1827;20756 P005.1801;20778 P005.1818;20805 P005.1802"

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

noncomputable def row1 : WeightedRow := ⟨mkRat (-123079) 67108864, degreeTerms% "04204 1;04205 -1;16812 -1;16856 -1;17163 -1;17233 -1;18334 -2;18369 -2;18782 -2;18824 -2;19292 -1;19334 -1;19843 -1;19894 -1;19921 -1;19938 -1;19975 -1;19996 -1;20312 -2;20360 -2;20596 -2;20654 -2;20719 -1;20756 -1;20778 -1;20805 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00475 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (833895) 67108864, degreeTerms% "00475 1;00478 -1;01291 -1;01708 -1;02561 -1;03108 -1;02638 -1;03232 -1;03096 -1;03607 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00478 P002.0695;01291 P002.0696;02561 P002.0697;02638 P002.0698;03096 P002.0699;01708 P002.0700;03108 P002.0701;03232 P002.0702;03607 P002.0703"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00475 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (32973) 2097152, degreeTerms% "00475 1;00476 -1;01428 -1;01708 -1;02632 -1;03108 -1;02781 -1;03232 -1;03222 -1;03607 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00476 P002.0695;01428 P002.0704;02632 P002.0705;02781 P002.0706;03222 P002.0761;01708 P002.0700;03108 P002.0701;03232 P002.0702;03607 P002.0703"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00475 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1806567) 33554432, degreeTerms% "00475 1;00487 -1;01280 -1;02561 -1;02632 -1;03108 -1;01699 -1;03096 -1;03222 -1;03607 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00487 P002.0695;01280 P002.0708;01699 P002.0763;02561 P002.0697;03096 P002.0699;02632 P002.0705;03222 P002.0761;03108 P002.0701;03607 P002.0703"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 2), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00475 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-578915) 33554432, degreeTerms% "00475 1;00483 -1;01417 -1;02638 -1;02781 -1;03232 -1;01699 -1;03096 -1;03222 -1;03607 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00483 P002.0695;01417 P002.0710;01699 P002.0763;02638 P002.0698;03096 P002.0699;02781 P002.0706;03222 P002.0761;03232 P002.0702;03607 P002.0703"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01419 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1350227) 8388608, degreeTerms% "01419 1;01423 -1;04215 -1;04364 -1;06338 -1;06771 -1;06387 -1;06797 -1;09159 -1;09349 -1;07600 -1;07846 -1;10378 -1;10709 -1;10404 -1;10723 -1;11247 -1;11472 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01423 P002.0708;04215 P002.0760;04364 P002.0712;06338 P002.0728;06771 P002.0714;06387 P002.0729;06797 P002.0716;09159 P002.0730;09349 P002.0718;07600 P002.0764;07846 P002.0720;10378 P002.0732;10709 P002.0722;10404 P002.0748;10723 P002.0724;11247 P002.0734;11472 P002.0726"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01419 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (459991) 16777216, degreeTerms% "01419 1;01428 -1;04120 -1;04364 -1;05648 -1;06771 -1;05683 -1;06797 -1;08467 -1;09349 -1;07279 -1;07846 -1;10034 -1;10709 -1;10048 -1;10723 -1;11069 -1;11472 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01428 P002.0708;04120 P002.0711;04364 P002.0712;05648 P002.0713;06771 P002.0714;05683 P002.0715;06797 P002.0716;08467 P002.0717;09349 P002.0718;07279 P002.0719;07846 P002.0720;10034 P002.0721;10709 P002.0722;10048 P002.0723;10723 P002.0724;11069 P002.0725;11472 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01419 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1302535) 33554432, degreeTerms% "01419 1;01422 -1;05015 -1;06338 -1;05648 -1;06771 -1;07440 -1;09159 -1;08467 -1;09349 -1;09760 -1;10378 -1;10034 -1;10709 -1;10957 -1;11247 -1;11069 -1;11472 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01422 P002.0708;05015 P002.0751;05648 P002.0713;06338 P002.0728;06771 P002.0714;07440 P002.0736;08467 P002.0717;09159 P002.0730;09349 P002.0718;09760 P002.0737;10034 P002.0721;10378 P002.0732;10709 P002.0722;10957 P002.0738;11069 P002.0725;11247 P002.0734;11472 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01419 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2451689) 33554432, degreeTerms% "01419 1;01421 -1;05064 -1;06387 -1;05683 -1;06797 -1;07440 -1;09159 -1;08467 -1;09349 -1;09793 -1;10404 -1;10048 -1;10723 -1;10957 -1;11247 -1;11069 -1;11472 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01421 P002.0708;05064 P005.1766;05683 P002.0715;06387 P002.0729;06797 P002.0716;07440 P002.0736;08467 P002.0717;09159 P002.0730;09349 P002.0718;09793 P002.0765;10048 P002.0723;10404 P002.0748;10723 P002.0724;10957 P002.0738;11069 P002.0725;11247 P002.0734;11472 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01419 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1629909) 33554432, degreeTerms% "01419 1;01420 -1;07076 -1;07600 -1;07279 -1;07846 -1;09760 -1;10378 -1;10034 -1;10709 -1;09793 -1;10404 -1;10048 -1;10723 -1;10957 -1;11247 -1;11069 -1;11472 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01420 P002.0708;07076 P002.0741;07279 P002.0719;07600 P002.0764;07846 P002.0720;09760 P002.0737;10034 P002.0721;10378 P002.0732;10709 P002.0722;09793 P002.0765;10048 P002.0723;10404 P002.0748;10723 P002.0724;10957 P002.0738;11069 P002.0725;11247 P002.0734;11472 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01282 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1473259) 67108864, degreeTerms% "01282 1;01291 -1;04072 -1;04322 -1;05494 -1;06660 -1;05543 -1;06714 -1;08339 -1;09221 -1;07250 -1;07786 -1;09859 -1;10478 -1;09908 -1;10534 -1;10999 -1;11425 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01291 P002.0708;04072 P002.0711;04322 P002.0712;05494 P002.0713;06660 P002.0714;05543 P002.0715;06714 P002.0716;08339 P002.0717;09221 P002.0718;07250 P002.0719;07786 P002.0720;09859 P002.0721;10478 P002.0722;09908 P002.0723;10534 P002.0724;10999 P002.0725;11425 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01282 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-97427) 33554432, degreeTerms% "01282 1;01286 -1;04214 -1;04322 -1;06212 -1;06660 -1;06261 -1;06714 -1;09092 -1;09221 -1;07599 -1;07786 -1;10279 -1;10478 -1;10311 -1;10534 -1;11200 -1;11425 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01286 P002.0708;04214 P002.0727;04322 P002.0712;06212 P002.0728;06660 P002.0714;06261 P002.0729;06714 P002.0716;09092 P005.1853;09221 P002.0718;07599 P002.0731;07786 P002.0720;10279 P002.0744;10478 P002.0722;10311 P002.0733;10534 P002.0724;11200 P002.0734;11425 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01282 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (3553717) 67108864, degreeTerms% "01282 1;01285 -1;04992 -1;05494 -1;06212 -1;06660 -1;07408 -1;08339 -1;09092 -1;09221 -1;09745 -1;09859 -1;10279 -1;10478 -1;10930 -1;10999 -1;11200 -1;11425 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01285 P002.0708;04992 P002.0751;05494 P002.0713;06212 P002.0728;06660 P002.0714;07408 P005.1854;08339 P002.0717;09092 P005.1853;09221 P002.0718;09745 P002.0758;09859 P002.0721;10279 P002.0744;10478 P002.0722;10930 P002.0738;10999 P002.0725;11200 P002.0734;11425 P002.0726"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01282 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-224837) 33554432, degreeTerms% "01282 1;01284 -1;05016 -1;05543 -1;06261 -1;06714 -1;07408 -1;08339 -1;09092 -1;09221 -1;09762 -1;09908 -1;10311 -1;10534 -1;10930 -1;10999 -1;11200 -1;11425 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01284 P002.0708;05016 P002.0739;05543 P002.0715;06261 P002.0729;06714 P002.0716;07408 P005.1854;08339 P002.0717;09092 P005.1853;09221 P002.0718;09762 P002.0740;09908 P002.0723;10311 P002.0733;10534 P002.0724;10930 P002.0738;10999 P002.0725;11200 P002.0734;11425 P002.0726"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01282 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (84081) 67108864, degreeTerms% "01282 1;01283 -1;07042 -1;07250 -1;07599 -1;07786 -1;09745 -1;09859 -1;10279 -1;10478 -1;09762 -1;09908 -1;10311 -1;10534 -1;10930 -1;10999 -1;11200 -1;11425 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01283 P002.0708;07042 P002.0741;07250 P002.0719;07599 P002.0731;07786 P002.0720;09745 P002.0758;09859 P002.0721;10279 P002.0744;10478 P002.0722;09762 P002.0740;09908 P002.0723;10311 P002.0733;10534 P002.0724;10930 P002.0738;10999 P002.0725;11200 P002.0734;11425 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02784
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02800

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04209 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1293813) 33554432, degreeTerms% "04209 1;04215 -1;16032 -1;16089 -1;16933 -1;17236 -1;16948 -1;17245 -1;18865 -1;19342 -1;17117 -1;17328 -1;19107 -1;19615 -1;19115 -1;19624 -1;20830 -1;20961 -1;17292 -1;17348 -1;19535 -1;19645 -1;19544 -1;19654 -1;20945 -1;20991 -1;20148 -1;20428 -1;21106 -1;21155 -1;21115 -1;21161 -1;21216 -1;21250 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04215 P005.1855;16032 P005.1856;16089 P005.1857;16933 P005.1858;17236 P005.1859;16948 P005.1860;17245 P005.1861;18865 P005.1862;19342 P005.1863;17117 P005.1864;17328 P005.1865;19107 P005.1866;19615 P005.1867;19115 P005.1868;19624 P005.1869;20830 P005.1870;20961 P005.1871;17292 P005.1872;17348 P005.1873;19535 P005.1874;19645 P005.1875;19544 P005.1876;19654 P005.1877;20945 P005.1878;20991 P005.1879;20148 P005.1880;20428 P005.1881;21106 P005.1882;21155 P005.1883;21115 P005.1884;21161 P005.1885;21216 P005.1886;21250 P005.1887"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.DegreeTransfer.Extensions.x4_246_0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04209 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2992595) 67108864, degreeTerms% "04209 1;04214 -1;16042 -1;16089 -1;16959 -1;17236 -1;16963 -1;17245 -1;18877 -1;19342 -1;17277 -1;17328 -1;19505 -1;19615 -1;19514 -1;19624 -1;20931 -1;20961 -1;17131 -1;17348 -1;19128 -1;19645 -1;19137 -1;19654 -1;20853 -1;20991 -1;20159 -1;20428 -1;21127 -1;21155 -1;21129 -1;21161 -1;21225 -1;21250 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04214 P005.1855;16042 P005.1888;16089 P005.1857;16959 P005.1889;17236 P005.1859;16963 P005.1890;17245 P005.1861;18877 P005.1891;19342 P005.1863;17277 P005.1892;17328 P005.1865;19505 P005.1893;19615 P005.1867;19514 P005.1894;19624 P005.1869;20931 P005.1895;20961 P005.1871;17131 P005.1896;17348 P005.1873;19128 P005.1897;19645 P005.1875;19137 P005.1898;19654 P005.1877;20853 P005.1899;20991 P005.1879;20159 P005.1900;20428 P005.1881;21127 P005.1901;21155 P005.1883;21129 P005.1902;21161 P005.1885;21225 P005.1903;21250 P005.1887"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.DegreeTransfer.Extensions.x4_246_1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04209 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-8136031) 67108864, degreeTerms% "04209 1;04213 -1;16859 -1;16933 -1;16959 -1;17236 -1;18829 -1;18865 -1;18877 -1;19342 -1;19017 -1;19107 -1;19505 -1;19615 -1;20806 -1;20830 -1;20931 -1;20961 -1;19038 -1;19535 -1;19128 -1;19645 -1;20815 -1;20945 -1;20853 -1;20991 -1;21090 -1;21106 -1;21127 -1;21155 -1;21179 -1;21216 -1;21225 -1;21250 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04213 P005.1855;16859 P005.1904;16933 P005.1858;16959 P005.1889;17236 P005.1859;18829 P005.1905;18865 P005.1862;18877 P005.1891;19342 P005.1863;19017 P005.1906;19107 P005.1866;19505 P005.1893;19615 P005.1867;20806 P005.1907;20830 P005.1870;20931 P005.1895;20961 P005.1871;19038 P005.1908;19535 P005.1874;19128 P005.1897;19645 P005.1875;20815 P005.1909;20945 P005.1878;20853 P005.1899;20991 P005.1879;21090 P005.1910;21106 P005.1882;21127 P005.1901;21155 P005.1883;21179 P005.1911;21216 P005.1886;21225 P005.1903;21250 P005.1887"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.DegreeTransfer.Extensions.x4_246_2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04209 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (4387379) 67108864, degreeTerms% "04209 1;04212 -1;16866 -1;16948 -1;16963 -1;17245 -1;18829 -1;18865 -1;18877 -1;19342 -1;19025 -1;19115 -1;19514 -1;19624 -1;20806 -1;20830 -1;20931 -1;20961 -1;19047 -1;19544 -1;19137 -1;19654 -1;20815 -1;20945 -1;20853 -1;20991 -1;21095 -1;21115 -1;21129 -1;21161 -1;21179 -1;21216 -1;21225 -1;21250 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04212 P005.1855;16866 P005.1912;16948 P005.1860;16963 P005.1890;17245 P005.1861;18829 P005.1905;18865 P005.1862;18877 P005.1891;19342 P005.1863;19025 P005.1913;19115 P005.1868;19514 P005.1894;19624 P005.1869;20806 P005.1907;20830 P005.1870;20931 P005.1895;20961 P005.1871;19047 P005.1914;19544 P005.1876;19137 P005.1898;19654 P005.1877;20815 P005.1909;20945 P005.1878;20853 P005.1899;20991 P005.1879;21095 P005.1915;21115 P005.1884;21129 P005.1902;21161 P005.1885;21179 P005.1911;21216 P005.1886;21225 P005.1903;21250 P005.1887"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.DegreeTransfer.Extensions.x4_246_3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04209 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (2522513) 67108864, degreeTerms% "04209 1;04211 -1;17014 -1;17117 -1;17277 -1;17328 -1;19017 -1;19107 -1;19505 -1;19615 -1;19025 -1;19115 -1;19514 -1;19624 -1;20806 -1;20830 -1;20931 -1;20961 -1;20109 -1;20148 -1;20159 -1;20428 -1;21090 -1;21106 -1;21127 -1;21155 -1;21095 -1;21115 -1;21129 -1;21161 -1;21179 -1;21216 -1;21225 -1;21250 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04211 P005.1855;17014 P005.1916;17117 P005.1864;17277 P005.1892;17328 P005.1865;19017 P005.1906;19107 P005.1866;19505 P005.1893;19615 P005.1867;19025 P005.1913;19115 P005.1868;19514 P005.1894;19624 P005.1869;20806 P005.1907;20830 P005.1870;20931 P005.1895;20961 P005.1871;20109 P005.1917;20148 P005.1880;20159 P005.1900;20428 P005.1881;21090 P005.1910;21106 P005.1882;21127 P005.1901;21155 P005.1883;21095 P005.1915;21115 P005.1884;21129 P005.1902;21161 P005.1885;21179 P005.1911;21216 P005.1886;21225 P005.1903;21250 P005.1887"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.DegreeTransfer.Extensions.x4_246_4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨246, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04209 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (2748395) 67108864, degreeTerms% "04209 1;04210 -1;17028 -1;17292 -1;17131 -1;17348 -1;19038 -1;19535 -1;19128 -1;19645 -1;19047 -1;19544 -1;19137 -1;19654 -1;20815 -1;20945 -1;20853 -1;20991 -1;20109 -1;20148 -1;20159 -1;20428 -1;21090 -1;21106 -1;21127 -1;21155 -1;21095 -1;21115 -1;21129 -1;21161 -1;21179 -1;21216 -1;21225 -1;21250 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04210 P005.1855;17028 P005.1918;17292 P005.1872;17131 P005.1896;17348 P005.1873;19038 P005.1908;19535 P005.1874;19128 P005.1897;19645 P005.1875;19047 P005.1914;19544 P005.1876;19137 P005.1898;19654 P005.1877;20815 P005.1909;20945 P005.1878;20853 P005.1899;20991 P005.1879;20109 P005.1917;20148 P005.1880;20159 P005.1900;20428 P005.1881;21090 P005.1910;21106 P005.1882;21127 P005.1901;21155 P005.1883;21095 P005.1915;21115 P005.1884;21129 P005.1902;21161 P005.1885;21179 P005.1911;21216 P005.1886;21225 P005.1903;21250 P005.1887"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.DegreeTransfer.Extensions.x4_246_5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00506 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1715559) 33554432, degreeTerms% "00506 1;00511 -1;01307 -1;01724 -1;02583 -2;03145 -2;03154 -1;03625 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00511 P002.0695;01307 P002.0708;01724 P002.0709;02583 P002.0697;03145 P002.0699;02583 P002.0705;03145 P002.0707;03154 P002.0701;03625 P002.0703"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00506 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (73601) 2097152, degreeTerms% "00506 1;00508 -1;01444 -1;01724 -1;02708 -2;03145 -2;03238 -1;03625 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00508 P002.0695;01444 P002.0710;01724 P002.0709;02708 P002.0698;03145 P002.0699;02708 P002.0742;03145 P002.0707;03238 P002.0766;03625 P002.0703"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00506 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1672815) 67108864, degreeTerms% "00506 1;00507 -1;01338 -1;02583 -1;02708 -1;03145 -1;01731 -1;03154 -1;03238 -1;03625 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00507 P002.0743;01338 P002.0696;02583 P002.0697;02708 P002.0698;03145 P002.0699;01731 P002.0767;03154 P002.0701;03238 P002.0766;03625 P002.0703"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-1672815) 67108864, degreeTerms% "00506 1;00507 -1;01338 -1;02583 -1;02708 -1;03145 -1;01731 -1;03154 -1;03238 -1;03625 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01437 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-4817149) 33554432, degreeTerms% "01437 1;01440 -1;04221 -1;04370 -1;06352 -2;06784 -2;09165 -1;09355 -1;07606 -1;07852 -1;10385 -2;10716 -2;11253 -1;11478 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01440 P002.0708;04221 P002.0760;04370 P002.0712;06352 P002.0728;06784 P002.0714;06352 P002.0729;06784 P002.0716;09165 P002.0730;09355 P002.0718;07606 P002.0764;07852 P002.0720;10385 P002.0732;10716 P002.0722;10385 P002.0748;10716 P002.0724;11253 P002.0734;11478 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01437 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-46457) 4194304, degreeTerms% "01437 1;01444 -1;04125 -1;04370 -1;05662 -2;06784 -2;08474 -1;09355 -1;07284 -1;07852 -1;10041 -2;10716 -2;11074 -1;11478 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01444 P002.0708;04125 P002.0711;04370 P002.0712;05662 P002.0713;06784 P002.0714;05662 P002.0715;06784 P002.0716;08474 P002.0717;09355 P002.0718;07284 P002.0719;07852 P002.0720;10041 P002.0721;10716 P002.0722;10041 P002.0723;10716 P002.0724;11074 P002.0725;11478 P002.0726"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01437 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (2687147) 67108864, degreeTerms% "01437 1;01439 -1;05040 -1;06352 -1;05662 -1;06784 -1;07453 -1;09165 -1;08474 -1;09355 -1;09787 -1;10385 -1;10041 -1;10716 -1;10963 -1;11253 -1;11074 -1;11478 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01439 P002.0745;05040 P002.0751;05662 P002.0713;06352 P002.0728;06784 P002.0714;07453 P002.0736;08474 P002.0717;09165 P002.0730;09355 P002.0718;09787 P002.0737;10041 P002.0721;10385 P002.0732;10716 P002.0722;10963 P002.0738;11074 P002.0725;11253 P002.0734;11478 P002.0726"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (2687147) 67108864, degreeTerms% "01437 1;01439 -1;05040 -1;06352 -1;05662 -1;06784 -1;07453 -1;09165 -1;08474 -1;09355 -1;09787 -1;10385 -1;10041 -1;10716 -1;10963 -1;11253 -1;11074 -1;11478 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (1, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01437 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2276225) 67108864, degreeTerms% "01437 1;01438 -1;07082 -1;07606 -1;07284 -1;07852 -1;09787 -2;10385 -2;10041 -2;10716 -2;10963 -1;11253 -1;11074 -1;11478 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01438 P002.0708;07082 P002.0741;07284 P002.0719;07606 P002.0764;07852 P002.0720;09787 P002.0737;10041 P002.0721;10385 P002.0732;10716 P002.0722;09787 P002.0759;10041 P002.0723;10385 P002.0748;10716 P002.0724;10963 P002.0738;11074 P002.0725;11253 P002.0734;11478 P002.0726"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01300 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-232885) 67108864, degreeTerms% "01300 1;01307 -1;04077 -1;04328 -1;05501 -2;06673 -2;08346 -1;09227 -1;07255 -1;07792 -1;09866 -2;10485 -2;11005 -1;11431 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01307 P002.0708;04077 P002.0711;04328 P002.0712;05501 P002.0713;06673 P002.0714;05501 P002.0715;06673 P002.0716;08346 P002.0717;09227 P002.0718;07255 P002.0719;07792 P002.0720;09866 P002.0721;10485 P002.0722;09866 P002.0723;10485 P002.0724;11005 P002.0725;11431 P002.0726"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02800
end
