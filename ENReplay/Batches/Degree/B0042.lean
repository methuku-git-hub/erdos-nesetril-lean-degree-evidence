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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02688

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01572 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (152683) 67108864, degreeTerms% "01572 1;01576 -1;04291 -1;04411 -1;06479 -1;06881 -1;06521 -1;06921 -1;09236 -1;09418 -1;07660 -1;07961 -1;10487 -1;10805 -1;10543 -1;10836 -1;11544 -1;11699 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01576 P002.0776;04291 P002.0798;04411 P002.0783;06479 P002.0799;06881 P002.0785;06521 P002.0800;06921 P002.0787;09236 P002.0801;09418 P002.0789;07660 P002.0802;07961 P002.0791;10487 P002.0803;10805 P002.0793;10543 P002.0804;10836 P002.0795;11544 P002.0805;11699 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01572 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-86631) 16777216, degreeTerms% "01572 1;01575 -1;05240 -1;05718 -1;06479 -1;06881 -1;08363 -1;08499 -1;09236 -1;09418 -1;09868 -1;10123 -1;10487 -1;10805 -1;11134 -1;11359 -1;11544 -1;11699 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01575 P002.0776;05240 P002.0807;05718 P002.0823;06479 P002.0799;06881 P002.0785;08363 P002.0808;08499 P002.0815;09236 P002.0801;09418 P002.0789;09868 P002.0809;10123 P002.0792;10487 P002.0803;10805 P002.0793;11134 P002.0810;11359 P002.0796;11544 P002.0805;11699 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01572 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-687499) 67108864, degreeTerms% "01572 1;01574 -1;05317 -1;05758 -1;06521 -1;06921 -1;08363 -1;08499 -1;09236 -1;09418 -1;09917 -1;10149 -1;10543 -1;10836 -1;11134 -1;11359 -1;11544 -1;11699 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01574 P002.0776;05317 P002.0816;05758 P002.0824;06521 P002.0800;06921 P002.0787;08363 P002.0808;08499 P002.0815;09236 P002.0801;09418 P002.0789;09917 P002.0812;10149 P002.0794;10543 P002.0804;10836 P002.0795;11134 P002.0810;11359 P002.0796;11544 P002.0805;11699 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01572 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (82147) 33554432, degreeTerms% "01572 1;01573 -1;07141 -1;07342 -1;07660 -1;07961 -1;09868 -1;10123 -1;10487 -1;10805 -1;09917 -1;10149 -1;10543 -1;10836 -1;11134 -1;11359 -1;11544 -1;11699 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01573 P002.0776;07141 P002.0811;07342 P002.0790;07660 P002.0802;07961 P002.0791;09868 P002.0809;10123 P002.0792;10487 P002.0803;10805 P002.0793;09917 P002.0812;10149 P002.0794;10543 P002.0804;10836 P002.0795;11134 P002.0810;11359 P002.0796;11544 P002.0805;11699 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04161 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-117749) 33554432, degreeTerms% "04161 1;04167 -1;16007 -1;16081 -1;16380 -1;16651 -1;16386 -1;16657 -1;17723 -1;17904 -1;16842 -1;17213 -1;18354 -1;18803 -1;18359 -1;18809 -1;19310 -1;19863 -1;16848 -1;17220 -1;18355 -1;18804 -1;18360 -1;18810 -1;19311 -1;19864 -1;19933 -1;19988 -1;20333 -1;20619 -1;20339 -1;20626 -1;20735 -1;20793 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04167 P002.0782;16007 P005.1771;16081 P005.1772;16380 P005.1837;16651 P005.1774;16386 P005.1838;16657 P005.1776;17723 P005.1833;17904 P005.1778;16842 P005.1779;17213 P005.1780;18354 P005.1781;18803 P005.1782;18359 P005.1783;18809 P005.1784;19310 P005.1785;19863 P005.1786;16848 P005.1787;17220 P005.1788;18355 P005.1789;18804 P005.1790;18360 P005.1841;18810 P005.1842;19311 P005.1793;19864 P005.1794;19933 P005.1795;19988 P005.1796;20333 P005.1797;20619 P005.1798;20339 P005.1799;20626 P005.1800;20735 P005.1801;20793 P005.1802"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04161 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2184837) 67108864, degreeTerms% "04161 1;04166 -1;16053 -1;16081 -1;16589 -1;16651 -1;16595 -1;16657 -1;17875 -1;17904 -1;17143 -1;17213 -1;18747 -1;18803 -1;18756 -1;18809 -1;19812 -1;19863 -1;17150 -1;17220 -1;18749 -1;18804 -1;18764 -1;18810 -1;19813 -1;19864 -1;19960 -1;19988 -1;20561 -1;20619 -1;20568 -1;20626 -1;20766 -1;20793 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04166 P002.0782;16053 P005.1803;16081 P005.1772;16589 P005.1804;16651 P005.1774;16595 P005.1805;16657 P005.1776;17875 P005.1806;17904 P005.1778;17143 P005.1807;17213 P005.1780;18747 P005.1808;18803 P005.1782;18756 P005.1809;18809 P005.1784;19812 P005.1810;19863 P005.1786;17150 P005.1811;17220 P005.1788;18749 P005.1812;18804 P005.1790;18764 P005.1813;18810 P005.1842;19813 P005.1814;19864 P005.1794;19960 P005.1815;19988 P005.1796;20561 P005.1816;20619 P005.1798;20568 P005.1817;20626 P005.1800;20766 P005.1818;20793 P005.1802"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04161 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (894525) 33554432, degreeTerms% "04161 1;04165 -1;16307 -1;16380 -1;16589 -1;16651 -1;17701 -1;17723 -1;17875 -1;17904 -1;18308 -1;18354 -1;18747 -1;18803 -1;19268 -1;19310 -1;19812 -1;19863 -1;18310 -1;18355 -1;18749 -1;18804 -1;19269 -1;19311 -1;19813 -1;19864 -1;20285 -1;20333 -1;20561 -1;20619 -1;20698 -1;20735 -1;20766 -1;20793 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04165 P002.0782;16307 P005.1820;16380 P005.1837;16589 P005.1804;16651 P005.1774;17701 P005.1821;17723 P005.1833;17875 P005.1806;17904 P005.1778;18308 P005.1822;18354 P005.1781;18747 P005.1808;18803 P005.1782;19268 P005.1823;19310 P005.1785;19812 P005.1810;19863 P005.1786;18310 P005.1824;18355 P005.1789;18749 P005.1812;18804 P005.1790;19269 P005.1825;19311 P005.1793;19813 P005.1814;19864 P005.1794;20285 P005.1826;20333 P005.1797;20561 P005.1816;20619 P005.1798;20698 P005.1827;20735 P005.1801;20766 P005.1818;20793 P005.1802"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04161 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (93365) 4194304, degreeTerms% "04161 1;04164 -1;16318 -1;16386 -1;16595 -1;16657 -1;17701 -1;17723 -1;17875 -1;17904 -1;18316 -1;18359 -1;18756 -1;18809 -1;19268 -1;19310 -1;19812 -1;19863 -1;18323 -1;18360 -1;18764 -1;18810 -1;19269 -1;19311 -1;19813 -1;19864 -1;20291 -1;20339 -1;20568 -1;20626 -1;20698 -1;20735 -1;20766 -1;20793 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04164 P002.0782;16318 P005.1834;16386 P005.1838;16595 P005.1805;16657 P005.1776;17701 P005.1821;17723 P005.1833;17875 P005.1806;17904 P005.1778;18316 P005.1830;18359 P005.1783;18756 P005.1809;18809 P005.1784;19268 P005.1823;19310 P005.1785;19812 P005.1810;19863 P005.1786;18323 P005.1835;18360 P005.1841;18764 P005.1813;18810 P005.1842;19269 P005.1825;19311 P005.1793;19813 P005.1814;19864 P005.1794;20291 P005.1832;20339 P005.1799;20568 P005.1817;20626 P005.1800;20698 P005.1827;20735 P005.1801;20766 P005.1818;20793 P005.1802"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.DegreeTransfer.Extensions.x4_127_3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04161 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (557741) 33554432, degreeTerms% "04161 1;04163 -1;16798 -1;16842 -1;17143 -1;17213 -1;18308 -1;18354 -1;18747 -1;18803 -1;18316 -1;18359 -1;18756 -1;18809 -1;19268 -1;19310 -1;19812 -1;19863 -1;19911 -1;19933 -1;19960 -1;19988 -1;20285 -1;20333 -1;20561 -1;20619 -1;20291 -1;20339 -1;20568 -1;20626 -1;20698 -1;20735 -1;20766 -1;20793 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04163 P002.0782;16798 P005.1829;16842 P005.1779;17143 P005.1807;17213 P005.1780;18308 P005.1822;18354 P005.1781;18747 P005.1808;18803 P005.1782;18316 P005.1830;18359 P005.1783;18756 P005.1809;18809 P005.1784;19268 P005.1823;19310 P005.1785;19812 P005.1810;19863 P005.1786;19911 P005.1831;19933 P005.1795;19960 P005.1815;19988 P005.1796;20285 P005.1826;20333 P005.1797;20561 P005.1816;20619 P005.1798;20291 P005.1832;20339 P005.1799;20568 P005.1817;20626 P005.1800;20698 P005.1827;20735 P005.1801;20766 P005.1818;20793 P005.1802"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04161 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-371887) 16777216, degreeTerms% "04161 1;04162 -1;16804 -1;16848 -1;17150 -1;17220 -1;18310 -1;18355 -1;18749 -1;18804 -1;18323 -1;18360 -1;18764 -1;18810 -1;19269 -1;19311 -1;19813 -1;19864 -1;19911 -1;19933 -1;19960 -1;19988 -1;20285 -1;20333 -1;20561 -1;20619 -1;20291 -1;20339 -1;20568 -1;20626 -1;20698 -1;20735 -1;20766 -1;20793 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04162 P002.0782;16804 P005.1836;16848 P005.1787;17150 P005.1811;17220 P005.1788;18310 P005.1824;18355 P005.1789;18749 P005.1812;18804 P005.1790;18323 P005.1835;18360 P005.1841;18764 P005.1813;18810 P005.1842;19269 P005.1825;19311 P005.1793;19813 P005.1814;19864 P005.1794;19911 P005.1831;19933 P005.1795;19960 P005.1815;19988 P005.1796;20285 P005.1826;20333 P005.1797;20561 P005.1816;20619 P005.1798;20291 P005.1832;20339 P005.1799;20568 P005.1817;20626 P005.1800;20698 P005.1827;20735 P005.1801;20766 P005.1818;20793 P005.1802"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.DegreeTransfer.Extensions.x4_127_5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00650 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2144589) 67108864, degreeTerms% "00650 1;00653 -1;01598 -1;01817 -1;02881 -1;03407 -1;03020 -1;03490 -1;03581 -1;03744 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00653 P001.0478;01598 P002.0768;01817 P002.0769;02881 P002.0821;03407 P002.0771;03020 P002.0829;03490 P002.0773;03581 P002.0822;03744 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00650 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-177331) 16777216, degreeTerms% "00650 1;00657 -1;01592 -1;01817 -1;02870 -1;03407 -1;03009 -1;03490 -1;03566 -1;03744 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00657 P001.0478;01592 P002.0776;01817 P002.0769;02870 P002.0817;03407 P002.0771;03009 P002.0820;03490 P002.0773;03566 P002.0813;03744 P002.0775"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00650 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (22109) 16777216, degreeTerms% "00650 1;00652 -1;02058 -1;02881 -1;02870 -1;03407 -1;03115 -1;03581 -1;03566 -1;03744 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00652 P001.0478;02058 P002.0780;02870 P002.0817;02881 P002.0821;03407 P002.0771;03115 P002.0781;03566 P002.0813;03581 P002.0822;03744 P002.0775"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00650 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-694753) 33554432, degreeTerms% "00650 1;00651 -1;02269 -1;03020 -1;03009 -1;03490 -1;03115 -1;03581 -1;03566 -1;03744 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00651 P001.0478;02269 P002.0814;03009 P002.0820;03020 P002.0829;03490 P002.0773;03115 P002.0781;03566 P002.0813;03581 P002.0822;03744 P002.0775"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01593 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-318425) 33554432, degreeTerms% "01593 1;01598 -1;04173 -1;04417 -1;05725 -1;06888 -1;05779 -1;06934 -1;08506 -1;09431 -1;07372 -1;08007 -1;10130 -1;10817 -1;10177 -1;10871 -1;11387 -1;11724 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01598 P002.0776;04173 P002.0782;04417 P002.0783;05725 P002.0823;06888 P002.0785;05779 P002.0824;06934 P002.0787;08506 P002.0815;09431 P002.0789;07372 P002.0790;08007 P002.0791;10130 P002.0792;10817 P002.0793;10177 P002.0825;10871 P002.0826;11387 P002.0796;11724 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01593 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-244793) 67108864, degreeTerms% "01593 1;01597 -1;04296 -1;04417 -1;06486 -1;06888 -1;06542 -1;06934 -1;09250 -1;09431 -1;07695 -1;08007 -1;10508 -1;10817 -1;10606 -1;10871 -1;11569 -1;11724 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01597 P002.0776;04296 P002.0818;04417 P002.0783;06486 P002.0799;06888 P002.0785;06542 P002.0800;06934 P002.0787;09250 P002.0801;09431 P002.0789;07695 P002.0819;08007 P002.0791;10508 P002.0803;10817 P002.0793;10606 P002.0804;10871 P002.0826;11569 P002.0805;11724 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02688
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02704

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01593 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1020681) 67108864, degreeTerms% "01593 1;01596 -1;05247 -1;05725 -1;06486 -1;06888 -1;08370 -1;08506 -1;09250 -1;09431 -1;09882 -1;10130 -1;10508 -1;10817 -1;11162 -1;11387 -1;11569 -1;11724 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01596 P002.0776;05247 P002.0807;05725 P002.0823;06486 P002.0799;06888 P002.0785;08370 P002.0808;08506 P002.0815;09250 P002.0801;09431 P002.0789;09882 P002.0809;10130 P002.0792;10508 P002.0803;10817 P002.0793;11162 P002.0810;11387 P002.0796;11569 P002.0805;11724 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01593 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-796145) 33554432, degreeTerms% "01593 1;01595 -1;05338 -1;05779 -1;06542 -1;06934 -1;08370 -1;08506 -1;09250 -1;09431 -1;09966 -1;10177 -1;10606 -1;10871 -1;11162 -1;11387 -1;11569 -1;11724 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01595 P002.0776;05338 P002.0816;05779 P002.0824;06542 P002.0800;06934 P002.0787;08370 P002.0808;08506 P002.0815;09250 P002.0801;09431 P002.0789;09966 P002.0812;10177 P002.0825;10606 P002.0804;10871 P002.0826;11162 P002.0810;11387 P002.0796;11569 P002.0805;11724 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01593 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-691683) 33554432, degreeTerms% "01593 1;01594 -1;07174 -1;07372 -1;07695 -1;08007 -1;09882 -1;10130 -1;10508 -1;10817 -1;09966 -1;10177 -1;10606 -1;10871 -1;11162 -1;11387 -1;11569 -1;11724 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01594 P002.0776;07174 P002.0811;07372 P002.0790;07695 P002.0819;08007 P002.0791;09882 P002.0809;10130 P002.0792;10508 P002.0803;10817 P002.0793;09966 P002.0812;10177 P002.0825;10606 P002.0804;10871 P002.0826;11162 P002.0810;11387 P002.0796;11569 P002.0805;11724 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04168 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (206995) 67108864, degreeTerms% "04168 1;04173 -1;16008 -1;16082 -1;16381 -1;16652 -1;16389 -1;16659 -1;17724 -1;17906 -1;16849 -2;17222 -2;18356 -2;18806 -2;18364 -2;18815 -2;19315 -2;19869 -2;19935 -1;19991 -1;20336 -1;20623 -1;20343 -1;20631 -1;20739 -1;20797 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04173 P002.0782;16008 P005.1771;16082 P005.1772;16381 P005.1837;16652 P005.1774;16389 P005.1838;16659 P005.1776;17724 P005.1833;17906 P005.1778;16849 P005.1779;17222 P005.1780;18356 P005.1781;18806 P005.1782;18364 P005.1839;18815 P005.1840;19315 P005.1785;19869 P005.1786;16849 P005.1787;17222 P005.1788;18356 P005.1789;18806 P005.1790;18364 P005.1841;18815 P005.1842;19315 P005.1793;19869 P005.1794;19935 P005.1843;19991 P005.1844;20336 P005.1797;20623 P005.1798;20343 P005.1799;20631 P005.1800;20739 P005.1801;20797 P005.1802"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04168 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-406509) 67108864, degreeTerms% "04168 1;04172 -1;16054 -1;16082 -1;16590 -1;16652 -1;16598 -1;16659 -1;17877 -1;17906 -1;17152 -2;17222 -2;18751 -2;18806 -2;18767 -2;18815 -2;19818 -2;19869 -2;19968 -1;19991 -1;20565 -1;20623 -1;20573 -1;20631 -1;20770 -1;20797 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04172 P002.0782;16054 P005.1803;16082 P005.1772;16590 P005.1804;16652 P005.1774;16598 P005.1805;16659 P005.1776;17877 P005.1806;17906 P005.1778;17152 P005.1807;17222 P005.1780;18751 P005.1808;18806 P005.1782;18767 P005.1809;18815 P005.1840;19818 P005.1810;19869 P005.1786;17152 P005.1811;17222 P005.1788;18751 P005.1812;18806 P005.1790;18767 P005.1813;18815 P005.1842;19818 P005.1814;19869 P005.1794;19968 P005.1815;19991 P005.1844;20565 P005.1816;20623 P005.1798;20573 P005.1817;20631 P005.1800;20770 P005.1818;20797 P005.1802"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04168 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (12721) 4194304, degreeTerms% "04168 1;04171 -1;16308 -1;16381 -1;16590 -1;16652 -1;17702 -1;17724 -1;17877 -1;17906 -1;18311 -2;18356 -2;18751 -2;18806 -2;19273 -2;19315 -2;19818 -2;19869 -2;20288 -1;20336 -1;20565 -1;20623 -1;20702 -1;20739 -1;20770 -1;20797 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04171 P002.0782;16308 P005.1820;16381 P005.1837;16590 P005.1804;16652 P005.1774;17702 P005.1821;17724 P005.1833;17877 P005.1806;17906 P005.1778;18311 P005.1822;18356 P005.1781;18751 P005.1808;18806 P005.1782;19273 P005.1823;19315 P005.1785;19818 P005.1810;19869 P005.1786;18311 P005.1824;18356 P005.1789;18751 P005.1812;18806 P005.1790;19273 P005.1825;19315 P005.1793;19818 P005.1814;19869 P005.1794;20288 P005.1826;20336 P005.1797;20565 P005.1816;20623 P005.1798;20702 P005.1827;20739 P005.1801;20770 P005.1818;20797 P005.1802"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04168 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (396223) 33554432, degreeTerms% "04168 1;04170 -1;16321 -1;16389 -1;16598 -1;16659 -1;17702 -1;17724 -1;17877 -1;17906 -1;18325 -2;18364 -2;18767 -2;18815 -2;19273 -2;19315 -2;19818 -2;19869 -2;20295 -1;20343 -1;20573 -1;20631 -1;20702 -1;20739 -1;20770 -1;20797 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04170 P002.0782;16321 P005.1834;16389 P005.1838;16598 P005.1805;16659 P005.1776;17702 P005.1821;17724 P005.1833;17877 P005.1806;17906 P005.1778;18325 P005.1830;18364 P005.1839;18767 P005.1809;18815 P005.1840;19273 P005.1823;19315 P005.1785;19818 P005.1810;19869 P005.1786;18325 P005.1835;18364 P005.1841;18767 P005.1813;18815 P005.1842;19273 P005.1825;19315 P005.1793;19818 P005.1814;19869 P005.1794;20295 P005.1832;20343 P005.1799;20573 P005.1817;20631 P005.1800;20702 P005.1827;20739 P005.1801;20770 P005.1818;20797 P005.1802"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.DegreeTransfer.Extensions.x4_127_3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04168 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (124537) 8388608, degreeTerms% "04168 1;04169 -1;16805 -1;16849 -1;17152 -1;17222 -1;18311 -1;18356 -1;18751 -1;18806 -1;18325 -1;18364 -1;18767 -1;18815 -1;19273 -1;19315 -1;19818 -1;19869 -1;19917 -1;19935 -1;19968 -1;19991 -1;20288 -1;20336 -1;20565 -1;20623 -1;20295 -1;20343 -1;20573 -1;20631 -1;20702 -1;20739 -1;20770 -1;20797 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04169 P005.1828;16805 P005.1829;16849 P005.1779;17152 P005.1807;17222 P005.1780;18311 P005.1822;18356 P005.1781;18751 P005.1808;18806 P005.1782;18325 P005.1830;18364 P005.1839;18767 P005.1809;18815 P005.1840;19273 P005.1823;19315 P005.1785;19818 P005.1810;19869 P005.1786;19917 P005.1831;19935 P005.1843;19968 P005.1815;19991 P005.1844;20288 P005.1826;20336 P005.1797;20565 P005.1816;20623 P005.1798;20295 P005.1832;20343 P005.1799;20573 P005.1817;20631 P005.1800;20702 P005.1827;20739 P005.1801;20770 P005.1818;20797 P005.1802"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (124537) 8388608, degreeTerms% "04168 1;04169 -1;16805 -1;16849 -1;17152 -1;17222 -1;18311 -1;18356 -1;18751 -1;18806 -1;18325 -1;18364 -1;18767 -1;18815 -1;19273 -1;19315 -1;19818 -1;19869 -1;19917 -1;19935 -1;19968 -1;19991 -1;20288 -1;20336 -1;20565 -1;20623 -1;20295 -1;20343 -1;20573 -1;20631 -1;20702 -1;20739 -1;20770 -1;20797 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00670 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (3751265) 67108864, degreeTerms% "00670 1;00673 -1;01619 -1;01830 -1;02923 -1;03442 -1;02978 -1;03436 -1;03602 -1;03757 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00673 P001.0478;01619 P002.0830;01830 P002.0769;02978 P002.0821;03436 P002.0771;02923 P002.0829;03442 P002.0831;03602 P002.0832;03757 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00670 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (1704235) 33554432, degreeTerms% "00670 1;00676 -1;01613 -1;01830 -1;02967 -1;03442 -1;02912 -1;03436 -1;03587 -1;03757 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00676 P001.0478;01613 P002.0776;01830 P002.0769;02912 P002.0817;03436 P002.0771;02967 P002.0820;03442 P002.0831;03587 P002.0813;03757 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00670 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2747801) 67108864, degreeTerms% "00670 1;00671 -1;02142 -1;02923 -1;02967 -1;03442 -1;03168 -1;03602 -1;03587 -1;03757 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00671 P001.0478;02142 P002.0833;02967 P002.0820;02923 P002.0829;03442 P002.0831;03168 P002.0781;03587 P002.0813;03602 P002.0832;03757 P002.0775"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 2, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00670 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (716309) 33554432, degreeTerms% "00670 1;00672 -1;02137 -1;02978 -1;02912 -1;03436 -1;03168 -1;03602 -1;03587 -1;03757 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00672 P001.0478;02137 P002.0780;02912 P002.0817;02978 P002.0821;03436 P002.0771;03168 P002.0781;03587 P002.0813;03602 P002.0832;03757 P002.0775"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01614 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-274385) 8388608, degreeTerms% "01614 1;01619 -1;04179 -1;04424 -1;05739 -1;06902 -1;05765 -1;06928 -1;08513 -1;09438 -1;07378 -1;08014 -1;10137 -1;10824 -1;10170 -1;10864 -1;11394 -1;11731 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01619 P002.0776;04179 P002.0782;04424 P002.0783;05739 P002.0823;06902 P002.0785;05765 P002.0824;06928 P002.0787;08513 P002.0815;09438 P002.0789;07378 P002.0790;08014 P002.0791;10137 P002.0792;10824 P002.0793;10170 P002.0825;10864 P002.0826;11394 P002.0796;11731 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01614 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-503631) 67108864, degreeTerms% "01614 1;01618 -1;04300 -1;04424 -1;06500 -1;06902 -1;06528 -1;06928 -1;09257 -1;09438 -1;07699 -1;08014 -1;10515 -1;10824 -1;10599 -1;10864 -1;11576 -1;11731 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01618 P002.0776;04300 P005.1849;04424 P002.0783;06500 P002.0799;06902 P002.0785;06528 P002.0800;06928 P002.0787;09257 P002.0801;09438 P002.0789;07699 P005.1850;08014 P002.0791;10515 P002.0803;10824 P002.0793;10599 P002.0804;10864 P002.0826;11576 P002.0805;11731 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01614 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-366061) 8388608, degreeTerms% "01614 1;01617 -1;05261 -1;05739 -1;06500 -1;06902 -1;08384 -1;08513 -1;09257 -1;09438 -1;09889 -1;10137 -1;10515 -1;10824 -1;11169 -1;11394 -1;11576 -1;11731 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01617 P002.0776;05261 P002.0807;05739 P002.0823;06500 P002.0799;06902 P002.0785;08384 P002.0808;08513 P002.0815;09257 P002.0801;09438 P002.0789;09889 P002.0809;10137 P002.0792;10515 P002.0803;10824 P002.0793;11169 P002.0810;11394 P002.0796;11576 P002.0805;11731 P002.0797"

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

end EN.Certificate.ReplayDegreeRows.Rows02704
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02720

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01614 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-179471) 16777216, degreeTerms% "01614 1;01616 -1;05324 -1;05765 -1;06528 -1;06928 -1;08384 -1;08513 -1;09257 -1;09438 -1;09959 -1;10170 -1;10599 -1;10864 -1;11169 -1;11394 -1;11576 -1;11731 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01616 P002.0776;05324 P002.0816;05765 P002.0824;06528 P002.0800;06928 P002.0787;08384 P002.0808;08513 P002.0815;09257 P002.0801;09438 P002.0789;09959 P002.0812;10170 P002.0825;10599 P002.0804;10864 P002.0826;11169 P002.0810;11394 P002.0796;11576 P002.0805;11731 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01614 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-600217) 16777216, degreeTerms% "01614 1;01615 -1;07181 -1;07378 -1;07699 -1;08014 -1;09889 -1;10137 -1;10515 -1;10824 -1;09959 -1;10170 -1;10599 -1;10864 -1;11169 -1;11394 -1;11576 -1;11731 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01615 P002.0776;07181 P002.0811;07378 P002.0790;07699 P005.1850;08014 P002.0791;09889 P002.0809;10137 P002.0792;10515 P002.0803;10824 P002.0793;09959 P002.0812;10170 P002.0825;10599 P002.0804;10864 P002.0826;11169 P002.0810;11394 P002.0796;11576 P002.0805;11731 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04174 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-510427) 67108864, degreeTerms% "04174 1;04179 -1;16009 -1;16083 -1;16383 -1;16654 -1;16387 -1;16658 -1;17725 -1;17907 -1;16850 -2;17223 -2;18357 -2;18807 -2;18363 -2;18814 -2;19316 -2;19870 -2;19936 -1;19992 -1;20337 -1;20624 -1;20342 -1;20630 -1;20740 -1;20798 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04179 P002.0782;16009 P005.1771;16083 P005.1772;16383 P005.1837;16654 P005.1774;16387 P005.1838;16658 P005.1776;17725 P005.1833;17907 P005.1778;16850 P005.1779;17223 P005.1780;18357 P005.1781;18807 P005.1782;18363 P005.1839;18814 P005.1840;19316 P005.1785;19870 P005.1786;16850 P005.1787;17223 P005.1788;18357 P005.1789;18807 P005.1790;18363 P005.1841;18814 P005.1842;19316 P005.1793;19870 P005.1794;19936 P005.1843;19992 P005.1844;20337 P005.1797;20624 P005.1798;20342 P005.1799;20630 P005.1800;20740 P005.1801;20798 P005.1802"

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
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04174 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-102069) 8388608, degreeTerms% "04174 1;04178 -1;16055 -1;16083 -1;16592 -1;16654 -1;16596 -1;16658 -1;17878 -1;17907 -1;17153 -2;17223 -2;18752 -2;18807 -2;18766 -2;18814 -2;19819 -2;19870 -2;19969 -1;19992 -1;20566 -1;20624 -1;20572 -1;20630 -1;20771 -1;20798 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04178 P002.0782;16055 P005.1803;16083 P005.1772;16592 P005.1804;16654 P005.1774;16596 P005.1805;16658 P005.1776;17878 P005.1806;17907 P005.1778;17153 P005.1807;17223 P005.1780;18752 P005.1808;18807 P005.1782;18766 P005.1809;18814 P005.1840;19819 P005.1810;19870 P005.1786;17153 P005.1811;17223 P005.1788;18752 P005.1812;18807 P005.1790;18766 P005.1813;18814 P005.1842;19819 P005.1814;19870 P005.1794;19969 P005.1815;19992 P005.1844;20566 P005.1816;20624 P005.1798;20572 P005.1817;20630 P005.1800;20771 P005.1818;20798 P005.1802"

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
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04174 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (95819) 16777216, degreeTerms% "04174 1;04177 -1;16310 -1;16383 -1;16592 -1;16654 -1;17704 -1;17725 -1;17878 -1;17907 -1;18312 -2;18357 -2;18752 -2;18807 -2;19274 -2;19316 -2;19819 -2;19870 -2;20289 -1;20337 -1;20566 -1;20624 -1;20703 -1;20740 -1;20771 -1;20798 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04177 P002.0782;16310 P005.1820;16383 P005.1837;16592 P005.1804;16654 P005.1774;17704 P005.1821;17725 P005.1833;17878 P005.1806;17907 P005.1778;18312 P005.1822;18357 P005.1781;18752 P005.1808;18807 P005.1782;19274 P005.1823;19316 P005.1785;19819 P005.1810;19870 P005.1786;18312 P005.1824;18357 P005.1789;18752 P005.1812;18807 P005.1790;19274 P005.1825;19316 P005.1793;19819 P005.1814;19870 P005.1794;20289 P005.1826;20337 P005.1797;20566 P005.1816;20624 P005.1798;20703 P005.1827;20740 P005.1801;20771 P005.1818;20798 P005.1802"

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

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04174 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (21249) 4194304, degreeTerms% "04174 1;04176 -1;16319 -1;16387 -1;16596 -1;16658 -1;17704 -1;17725 -1;17878 -1;17907 -1;18324 -2;18363 -2;18766 -2;18814 -2;19274 -2;19316 -2;19819 -2;19870 -2;20294 -1;20342 -1;20572 -1;20630 -1;20703 -1;20740 -1;20771 -1;20798 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04176 P002.0782;16319 P005.1834;16387 P005.1838;16596 P005.1805;16658 P005.1776;17704 P005.1821;17725 P005.1833;17878 P005.1806;17907 P005.1778;18324 P005.1830;18363 P005.1839;18766 P005.1809;18814 P005.1840;19274 P005.1823;19316 P005.1785;19819 P005.1810;19870 P005.1786;18324 P005.1835;18363 P005.1841;18766 P005.1813;18814 P005.1842;19274 P005.1825;19316 P005.1793;19819 P005.1814;19870 P005.1794;20294 P005.1832;20342 P005.1799;20572 P005.1817;20630 P005.1800;20703 P005.1827;20740 P005.1801;20771 P005.1818;20798 P005.1802"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.DegreeTransfer.Extensions.x4_127_3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04174 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (212251) 33554432, degreeTerms% "04174 1;04175 -1;16806 -1;16850 -1;17153 -1;17223 -1;18312 -1;18357 -1;18752 -1;18807 -1;18324 -1;18363 -1;18766 -1;18814 -1;19274 -1;19316 -1;19819 -1;19870 -1;19918 -1;19936 -1;19969 -1;19992 -1;20289 -1;20337 -1;20566 -1;20624 -1;20294 -1;20342 -1;20572 -1;20630 -1;20703 -1;20740 -1;20771 -1;20798 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04175 P005.1828;16806 P005.1829;16850 P005.1779;17153 P005.1807;17223 P005.1780;18312 P005.1822;18357 P005.1781;18752 P005.1808;18807 P005.1782;18324 P005.1830;18363 P005.1839;18766 P005.1809;18814 P005.1840;19274 P005.1823;19316 P005.1785;19819 P005.1810;19870 P005.1786;19918 P005.1831;19936 P005.1843;19969 P005.1815;19992 P005.1844;20289 P005.1826;20337 P005.1797;20566 P005.1816;20624 P005.1798;20294 P005.1832;20342 P005.1799;20572 P005.1817;20630 P005.1800;20703 P005.1827;20740 P005.1801;20771 P005.1818;20798 P005.1802"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (212251) 33554432, degreeTerms% "04174 1;04175 -1;16806 -1;16850 -1;17153 -1;17223 -1;18312 -1;18357 -1;18752 -1;18807 -1;18324 -1;18363 -1;18766 -1;18814 -1;19274 -1;19316 -1;19819 -1;19870 -1;19918 -1;19936 -1;19969 -1;19992 -1;20289 -1;20337 -1;20566 -1;20624 -1;20294 -1;20342 -1;20572 -1;20630 -1;20703 -1;20740 -1;20771 -1;20798 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01631 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1740535) 67108864, degreeTerms% "01631 1;01635 -1;04185 -1;04429 -1;05784 -2;06946 -2;08517 -1;09443 -1;07330 -1;07954 -1;10144 -2;10831 -2;11400 -1;11737 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01635 P002.0776;04185 P002.0782;04429 P002.0783;05784 P002.0784;06946 P002.0785;05784 P002.0786;06946 P002.0787;08517 P002.0815;09443 P002.0789;07330 P002.0790;07954 P002.0791;10144 P002.0792;10831 P002.0793;10144 P002.0794;10831 P002.0795;11400 P002.0796;11737 P002.0797"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01631 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-238563) 8388608, degreeTerms% "01631 1;01634 -1;04313 -1;04429 -1;06556 -2;06946 -2;09277 -1;09443 -1;07653 -1;07954 -1;10536 -2;10831 -2;11582 -1;11737 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01634 P002.0776;04313 P002.0798;04429 P002.0783;06556 P002.0799;06946 P002.0785;06556 P002.0800;06946 P002.0787;09277 P002.0801;09443 P002.0789;07653 P002.0802;07954 P002.0791;10536 P002.0803;10831 P002.0793;10536 P002.0804;10831 P002.0795;11582 P002.0805;11737 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01631 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2474961) 67108864, degreeTerms% "01631 1;01633 -1;05345 -1;05784 -1;06556 -1;06946 -1;08423 -1;08517 -1;09277 -1;09443 -1;09910 -1;10144 -1;10536 -1;10831 -1;11175 -1;11400 -1;11582 -1;11737 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01633 P002.0806;05345 P002.0807;05784 P002.0784;06556 P002.0799;06946 P002.0785;08423 P002.0808;08517 P002.0815;09277 P002.0801;09443 P002.0789;09910 P002.0809;10144 P002.0792;10536 P002.0803;10831 P002.0793;11175 P002.0810;11400 P002.0796;11582 P002.0805;11737 P002.0797"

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

noncomputable def row11 : WeightedRow := ⟨mkRat (-2474961) 67108864, degreeTerms% "01631 1;01633 -1;05345 -1;05784 -1;06556 -1;06946 -1;08423 -1;08517 -1;09277 -1;09443 -1;09910 -1;10144 -1;10536 -1;10831 -1;11175 -1;11400 -1;11582 -1;11737 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01631 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-278217) 33554432, degreeTerms% "01631 1;01632 -1;07134 -1;07330 -1;07653 -1;07954 -1;09910 -2;10144 -2;10536 -2;10831 -2;11175 -1;11400 -1;11582 -1;11737 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01632 P002.0776;07134 P002.0811;07330 P002.0790;07653 P002.0802;07954 P002.0791;09910 P002.0809;10144 P002.0792;10536 P002.0803;10831 P002.0793;09910 P002.0812;10144 P002.0794;10536 P002.0804;10831 P002.0795;11175 P002.0810;11400 P002.0796;11582 P002.0805;11737 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04180 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-919465) 67108864, degreeTerms% "04180 1;04185 -1;16010 -1;16084 -1;16390 -2;16661 -2;17726 -1;17908 -1;16840 -1;17212 -1;18358 -2;18808 -2;19317 -1;19871 -1;16852 -1;17225 -1;18365 -2;18816 -2;19322 -1;19877 -1;19931 -1;19986 -1;20344 -2;20632 -2;20741 -1;20799 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04185 P002.0782;16010 P005.1771;16084 P005.1772;16390 P005.1773;16661 P005.1774;16390 P005.1775;16661 P005.1776;17726 P005.1833;17908 P005.1778;16840 P005.1779;17212 P005.1780;18358 P005.1781;18808 P005.1782;18358 P005.1783;18808 P005.1784;19317 P005.1785;19871 P005.1786;16852 P005.1787;17225 P005.1788;18365 P005.1789;18816 P005.1790;18365 P005.1791;18816 P005.1792;19322 P005.1793;19877 P005.1794;19931 P005.1795;19986 P005.1796;20344 P005.1797;20632 P005.1798;20344 P005.1799;20632 P005.1800;20741 P005.1801;20799 P005.1802"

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
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04180 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1300685) 67108864, degreeTerms% "04180 1;04184 -1;16057 -1;16084 -1;16600 -2;16661 -2;17881 -1;17908 -1;17142 -1;17212 -1;18755 -2;18808 -2;19820 -1;19871 -1;17155 -1;17225 -1;18770 -2;18816 -2;19826 -1;19877 -1;19958 -1;19986 -1;20574 -2;20632 -2;20772 -1;20799 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04184 P002.0782;16057 P005.1803;16084 P005.1772;16600 P005.1804;16661 P005.1774;16600 P005.1805;16661 P005.1776;17881 P005.1806;17908 P005.1778;17142 P005.1807;17212 P005.1780;18755 P005.1808;18808 P005.1782;18755 P005.1809;18808 P005.1784;19820 P005.1810;19871 P005.1786;17155 P005.1811;17225 P005.1788;18770 P005.1812;18816 P005.1790;18770 P005.1813;18816 P005.1792;19826 P005.1814;19877 P005.1794;19958 P005.1815;19986 P005.1796;20574 P005.1816;20632 P005.1798;20574 P005.1817;20632 P005.1800;20772 P005.1818;20799 P005.1802"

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
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04180 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-188327) 33554432, degreeTerms% "04180 1;04183 -1;16322 -1;16390 -1;16600 -1;16661 -1;17710 -1;17726 -1;17881 -1;17908 -1;18315 -1;18358 -1;18755 -1;18808 -1;19275 -1;19317 -1;19820 -1;19871 -1;18328 -1;18365 -1;18770 -1;18816 -1;19280 -1;19322 -1;19826 -1;19877 -1;20296 -1;20344 -1;20574 -1;20632 -1;20704 -1;20741 -1;20772 -1;20799 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04183 P005.1819;16322 P005.1820;16390 P005.1773;16600 P005.1804;16661 P005.1774;17710 P005.1821;17726 P005.1833;17881 P005.1806;17908 P005.1778;18315 P005.1822;18358 P005.1781;18755 P005.1808;18808 P005.1782;19275 P005.1823;19317 P005.1785;19820 P005.1810;19871 P005.1786;18328 P005.1824;18365 P005.1789;18770 P005.1812;18816 P005.1790;19280 P005.1825;19322 P005.1793;19826 P005.1814;19877 P005.1794;20296 P005.1826;20344 P005.1797;20574 P005.1816;20632 P005.1798;20704 P005.1827;20741 P005.1801;20772 P005.1818;20799 P005.1802"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02720
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02736

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04180 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-188327) 33554432, degreeTerms% "04180 1;04183 -1;16322 -1;16390 -1;16600 -1;16661 -1;17710 -1;17726 -1;17881 -1;17908 -1;18315 -1;18358 -1;18755 -1;18808 -1;19275 -1;19317 -1;19820 -1;19871 -1;18328 -1;18365 -1;18770 -1;18816 -1;19280 -1;19322 -1;19826 -1;19877 -1;20296 -1;20344 -1;20574 -1;20632 -1;20704 -1;20741 -1;20772 -1;20799 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04183 P005.1819;16322 P005.1820;16390 P005.1773;16600 P005.1804;16661 P005.1774;17710 P005.1821;17726 P005.1833;17881 P005.1806;17908 P005.1778;18315 P005.1822;18358 P005.1781;18755 P005.1808;18808 P005.1782;19275 P005.1823;19317 P005.1785;19820 P005.1810;19871 P005.1786;18328 P005.1824;18365 P005.1789;18770 P005.1812;18816 P005.1790;19280 P005.1825;19322 P005.1793;19826 P005.1814;19877 P005.1794;20296 P005.1826;20344 P005.1797;20574 P005.1816;20632 P005.1798;20704 P005.1827;20741 P005.1801;20772 P005.1818;20799 P005.1802"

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
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04180 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1975) 524288, degreeTerms% "04180 1;04182 -1;16797 -1;16840 -1;17142 -1;17212 -1;18315 -2;18358 -2;18755 -2;18808 -2;19275 -1;19317 -1;19820 -1;19871 -1;19909 -1;19931 -1;19958 -1;19986 -1;20296 -2;20344 -2;20574 -2;20632 -2;20704 -1;20741 -1;20772 -1;20799 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04182 P002.0782;16797 P005.1829;16840 P005.1779;17142 P005.1807;17212 P005.1780;18315 P005.1822;18358 P005.1781;18755 P005.1808;18808 P005.1782;18315 P005.1830;18358 P005.1783;18755 P005.1809;18808 P005.1784;19275 P005.1823;19317 P005.1785;19820 P005.1810;19871 P005.1786;19909 P005.1831;19931 P005.1795;19958 P005.1815;19986 P005.1796;20296 P005.1826;20344 P005.1797;20574 P005.1816;20632 P005.1798;20296 P005.1832;20344 P005.1799;20574 P005.1817;20632 P005.1800;20704 P005.1827;20741 P005.1801;20772 P005.1818;20799 P005.1802"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04180 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1660477) 67108864, degreeTerms% "04180 1;04181 -1;16808 -1;16852 -1;17155 -1;17225 -1;18328 -2;18365 -2;18770 -2;18816 -2;19280 -1;19322 -1;19826 -1;19877 -1;19909 -1;19931 -1;19958 -1;19986 -1;20296 -2;20344 -2;20574 -2;20632 -2;20704 -1;20741 -1;20772 -1;20799 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04181 P002.0782;16808 P005.1836;16852 P005.1787;17155 P005.1811;17225 P005.1788;18328 P005.1824;18365 P005.1789;18770 P005.1812;18816 P005.1790;18328 P005.1835;18365 P005.1791;18770 P005.1813;18816 P005.1792;19280 P005.1825;19322 P005.1793;19826 P005.1814;19877 P005.1794;19909 P005.1831;19931 P005.1795;19958 P005.1815;19986 P005.1796;20296 P005.1826;20344 P005.1797;20574 P005.1816;20632 P005.1798;20296 P005.1832;20344 P005.1799;20574 P005.1817;20632 P005.1800;20704 P005.1827;20741 P005.1801;20772 P005.1818;20799 P005.1802"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.DegreeTransfer.Extensions.x4_127_5 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04186 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (903977) 67108864, degreeTerms% "04186 1;04190 -1;16011 -1;16085 -1;16391 -2;16662 -2;17727 -1;17909 -1;16843 -2;17214 -2;18360 -4;18810 -4;19318 -2;19872 -2;19932 -1;19987 -1;20345 -2;20633 -2;20742 -1;20800 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04190 P002.0782;16011 P005.1771;16085 P005.1772;16391 P005.1773;16662 P005.1774;16391 P005.1775;16662 P005.1776;17727 P005.1833;17909 P005.1778;16843 P005.1779;17214 P005.1780;18360 P005.1781;18810 P005.1782;18360 P005.1783;18810 P005.1784;19318 P005.1785;19872 P005.1786;16843 P005.1787;17214 P005.1788;18360 P005.1789;18810 P005.1790;18360 P005.1791;18810 P005.1792;19318 P005.1793;19872 P005.1794;19932 P005.1795;19987 P005.1796;20345 P005.1797;20633 P005.1798;20345 P005.1799;20633 P005.1800;20742 P005.1801;20800 P005.1802"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04186 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1039895) 33554432, degreeTerms% "04186 1;04189 -1;16058 -1;16085 -1;16601 -2;16662 -2;17882 -1;17909 -1;17144 -2;17214 -2;18757 -4;18810 -4;19821 -2;19872 -2;19959 -1;19987 -1;20575 -2;20633 -2;20773 -1;20800 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04189 P002.0782;16058 P005.1803;16085 P005.1772;16601 P005.1804;16662 P005.1774;16601 P005.1805;16662 P005.1776;17882 P005.1806;17909 P005.1778;17144 P005.1807;17214 P005.1780;18757 P005.1808;18810 P005.1782;18757 P005.1809;18810 P005.1784;19821 P005.1810;19872 P005.1786;17144 P005.1811;17214 P005.1788;18757 P005.1812;18810 P005.1790;18757 P005.1813;18810 P005.1792;19821 P005.1814;19872 P005.1794;19959 P005.1815;19987 P005.1796;20575 P005.1816;20633 P005.1798;20575 P005.1817;20633 P005.1800;20773 P005.1818;20800 P005.1802"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04186 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-36263) 4194304, degreeTerms% "04186 1;04188 -1;16323 -1;16391 -1;16601 -1;16662 -1;17711 -1;17727 -1;17882 -1;17909 -1;18317 -2;18360 -2;18757 -2;18810 -2;19276 -2;19318 -2;19821 -2;19872 -2;20297 -1;20345 -1;20575 -1;20633 -1;20705 -1;20742 -1;20773 -1;20800 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04188 P005.1819;16323 P005.1820;16391 P005.1773;16601 P005.1804;16662 P005.1774;17711 P005.1821;17727 P005.1833;17882 P005.1806;17909 P005.1778;18317 P005.1822;18360 P005.1781;18757 P005.1808;18810 P005.1782;19276 P005.1823;19318 P005.1785;19821 P005.1810;19872 P005.1786;18317 P005.1824;18360 P005.1789;18757 P005.1812;18810 P005.1790;19276 P005.1825;19318 P005.1793;19821 P005.1814;19872 P005.1794;20297 P005.1826;20345 P005.1797;20575 P005.1816;20633 P005.1798;20705 P005.1827;20742 P005.1801;20773 P005.1818;20800 P005.1802"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4_127_2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def row6 : WeightedRow := ⟨mkRat (-36263) 4194304, degreeTerms% "04186 1;04188 -1;16323 -1;16391 -1;16601 -1;16662 -1;17711 -1;17727 -1;17882 -1;17909 -1;18317 -2;18360 -2;18757 -2;18810 -2;19276 -2;19318 -2;19821 -2;19872 -2;20297 -1;20345 -1;20575 -1;20633 -1;20705 -1;20742 -1;20773 -1;20800 -1"⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04186 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-597047) 67108864, degreeTerms% "04186 1;04187 -1;16799 -1;16843 -1;17144 -1;17214 -1;18317 -2;18360 -2;18757 -2;18810 -2;19276 -1;19318 -1;19821 -1;19872 -1;19910 -1;19932 -1;19959 -1;19987 -1;20297 -2;20345 -2;20575 -2;20633 -2;20705 -1;20742 -1;20773 -1;20800 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04187 P005.1828;16799 P005.1829;16843 P005.1779;17144 P005.1807;17214 P005.1780;18317 P005.1822;18360 P005.1781;18757 P005.1808;18810 P005.1782;18317 P005.1830;18360 P005.1783;18757 P005.1809;18810 P005.1784;19276 P005.1823;19318 P005.1785;19821 P005.1810;19872 P005.1786;19910 P005.1831;19932 P005.1795;19959 P005.1815;19987 P005.1796;20297 P005.1826;20345 P005.1797;20575 P005.1816;20633 P005.1798;20297 P005.1832;20345 P005.1799;20575 P005.1817;20633 P005.1800;20705 P005.1827;20742 P005.1801;20773 P005.1818;20800 P005.1802"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4_127_4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-597047) 67108864, degreeTerms% "04186 1;04187 -1;16799 -1;16843 -1;17144 -1;17214 -1;18317 -2;18360 -2;18757 -2;18810 -2;19276 -1;19318 -1;19821 -1;19872 -1;19910 -1;19932 -1;19959 -1;19987 -1;20297 -2;20345 -2;20575 -2;20633 -2;20705 -1;20742 -1;20773 -1;20800 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01651 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3430155) 67108864, degreeTerms% "01651 1;01656 -1;04197 -1;04435 -1;05789 -1;06953 -1;05796 -1;06959 -1;08522 -1;09455 -1;07349 -1;07974 -1;10156 -1;10850 -1;10163 -1;10857 -1;11420 -1;11749 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01656 P002.0776;04197 P002.0782;04435 P002.0783;05789 P002.0784;06953 P002.0785;05796 P002.0786;06959 P002.0787;08522 P002.0815;09455 P002.0789;07349 P002.0790;07974 P002.0791;10156 P002.0792;10850 P002.0793;10163 P002.0794;10857 P002.0795;11420 P002.0796;11749 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01651 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-28115) 1048576, degreeTerms% "01651 1;01655 -1;04306 -1;04435 -1;06563 -1;06953 -1;06577 -1;06959 -1;09290 -1;09455 -1;07671 -1;07974 -1;10557 -1;10850 -1;10564 -1;10857 -1;11594 -1;11749 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01655 P002.0776;04306 P002.0818;04435 P002.0783;06563 P002.0799;06953 P002.0785;06577 P002.0800;06959 P002.0787;09290 P002.0801;09455 P002.0789;07671 P002.0802;07974 P002.0791;10557 P002.0803;10850 P002.0793;10564 P002.0804;10857 P002.0795;11594 P002.0805;11749 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01651 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-115611) 4194304, degreeTerms% "01651 1;01654 -1;05352 -1;05789 -1;06563 -1;06953 -1;08430 -1;08522 -1;09290 -1;09455 -1;09924 -1;10156 -1;10557 -1;10850 -1;11195 -1;11420 -1;11594 -1;11749 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01654 P002.0776;05352 P002.0807;05789 P002.0784;06563 P002.0799;06953 P002.0785;08430 P002.0808;08522 P002.0815;09290 P002.0801;09455 P002.0789;09924 P002.0809;10156 P002.0792;10557 P002.0803;10850 P002.0793;11195 P002.0810;11420 P002.0796;11594 P002.0805;11749 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01651 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1516083) 33554432, degreeTerms% "01651 1;01653 -1;05366 -1;05796 -1;06577 -1;06959 -1;08430 -1;08522 -1;09290 -1;09455 -1;09931 -1;10163 -1;10564 -1;10857 -1;11195 -1;11420 -1;11594 -1;11749 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01653 P002.0776;05366 P002.0816;05796 P002.0786;06577 P002.0800;06959 P002.0787;08430 P002.0808;08522 P002.0815;09290 P002.0801;09455 P002.0789;09931 P002.0812;10163 P002.0794;10564 P002.0804;10857 P002.0795;11195 P002.0810;11420 P002.0796;11594 P002.0805;11749 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01651 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5870033) 67108864, degreeTerms% "01651 1;01652 -1;07148 -1;07349 -1;07671 -1;07974 -1;09924 -1;10156 -1;10557 -1;10850 -1;09931 -1;10163 -1;10564 -1;10857 -1;11195 -1;11420 -1;11594 -1;11749 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01652 P002.0776;07148 P002.0811;07349 P002.0790;07671 P002.0802;07974 P002.0791;09924 P002.0809;10156 P002.0792;10557 P002.0803;10850 P002.0793;09931 P002.0812;10163 P002.0794;10564 P002.0804;10857 P002.0795;11195 P002.0810;11420 P002.0796;11594 P002.0805;11749 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04191 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-23059) 67108864, degreeTerms% "04191 1;04197 -1;16012 -1;16086 -1;16392 -1;16663 -1;16393 -1;16664 -1;17728 -1;17911 -1;16844 -1;17216 -1;18361 -1;18812 -1;18362 -1;18813 -1;19321 -1;19876 -1;16853 -1;17227 -1;18366 -1;18818 -1;18367 -1;18819 -1;19325 -1;19881 -1;19934 -1;19990 -1;20349 -1;20638 -1;20350 -1;20639 -1;20746 -1;20803 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04197 P002.0782;16012 P005.1771;16086 P005.1772;16392 P005.1773;16663 P005.1774;16393 P005.1775;16664 P005.1776;17728 P005.1833;17911 P005.1778;16844 P005.1779;17216 P005.1780;18361 P005.1781;18812 P005.1782;18362 P005.1783;18813 P005.1784;19321 P005.1785;19876 P005.1786;16853 P005.1787;17227 P005.1788;18366 P005.1789;18818 P005.1790;18367 P005.1791;18819 P005.1792;19325 P005.1793;19881 P005.1794;19934 P005.1795;19990 P005.1796;20349 P005.1797;20638 P005.1798;20350 P005.1799;20639 P005.1800;20746 P005.1801;20803 P005.1802"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.Extensions.x4_127_0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨127, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04191 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2198183) 67108864, degreeTerms% "04191 1;04196 -1;16059 -1;16086 -1;16602 -1;16663 -1;16604 -1;16664 -1;17884 -1;17911 -1;17146 -1;17216 -1;18759 -1;18812 -1;18760 -1;18813 -1;19825 -1;19876 -1;17157 -1;17227 -1;18772 -1;18818 -1;18773 -1;18819 -1;19830 -1;19881 -1;19962 -1;19990 -1;20580 -1;20638 -1;20581 -1;20639 -1;20776 -1;20803 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04196 P002.0782;16059 P005.1803;16086 P005.1772;16602 P005.1804;16663 P005.1774;16604 P005.1805;16664 P005.1776;17884 P005.1806;17911 P005.1778;17146 P005.1807;17216 P005.1780;18759 P005.1808;18812 P005.1782;18760 P005.1809;18813 P005.1784;19825 P005.1810;19876 P005.1786;17157 P005.1811;17227 P005.1788;18772 P005.1812;18818 P005.1790;18773 P005.1813;18819 P005.1792;19830 P005.1814;19881 P005.1794;19962 P005.1815;19990 P005.1796;20580 P005.1816;20638 P005.1798;20581 P005.1817;20639 P005.1800;20776 P005.1818;20803 P005.1802"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.Extensions.x4_127_1 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows02736
end
