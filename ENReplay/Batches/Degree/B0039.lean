module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P005
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeDirect
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import ENReplay.Keys.P004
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
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import ENReplay.Keys.P002
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows02496

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04074 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-799428602435510126895125864253861827) 13856374333745918986868891555570122752, degreeTerms% "04074 1;04078 -1;15992 -1;16066 -1;16348 -2;16618 -2;17699 -1;17874 -1;16822 -2;17180 -2;18308 -4;18747 -4;19233 -2;19769 -2;19910 -1;19959 -1;20245 -2;20512 -2;20676 -1;20748 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04078 P002.0711;15992 P005.1691;16066 P005.1692;16348 P005.1693;16618 P005.1694;16348 P005.1695;16618 P005.1696;17699 P005.1697;17874 P005.1698;16822 P005.1699;17180 P005.1700;18308 P005.1701;18747 P005.1702;18308 P005.1703;18747 P005.1704;19233 P005.1705;19769 P005.1706;16822 P005.1707;17180 P005.1708;18308 P005.1709;18747 P005.1710;18308 P005.1711;18747 P005.1712;19233 P005.1713;19769 P005.1714;19910 P005.1715;19959 P005.1716;20245 P005.1717;20512 P005.1718;20245 P005.1719;20512 P005.1720;20676 P005.1721;20748 P005.1722"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04074 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (622159) 33554432, degreeTerms% "04074 1;04077 -1;16033 -1;16066 -1;16551 -2;16618 -2;17852 -1;17874 -1;17118 -2;17180 -2;18710 -4;18747 -4;19727 -2;19769 -2;19941 -1;19959 -1;20464 -2;20512 -2;20711 -1;20748 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04077 P002.0711;16033 P005.1723;16066 P005.1692;16551 P005.1724;16618 P005.1694;16551 P005.1725;16618 P005.1696;17852 P005.1726;17874 P005.1698;17118 P005.1727;17180 P005.1700;18710 P005.1754;18747 P005.1702;18710 P005.1729;18747 P005.1704;19727 P005.1730;19769 P005.1706;17118 P005.1731;17180 P005.1708;18710 P005.1755;18747 P005.1710;18710 P005.1733;18747 P005.1712;19727 P005.1734;19769 P005.1714;19941 P005.1735;19959 P005.1716;20464 P005.1736;20512 P005.1718;20464 P005.1737;20512 P005.1720;20711 P005.1738;20748 P005.1722"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04074 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-35307891404106556524440558514157475) 1154697861145493248905740962964176896, degreeTerms% "04074 1;04076 -1;16261 -1;16348 -1;16551 -1;16618 -1;17668 -1;17699 -1;17852 -1;17874 -1;18278 -2;18308 -2;18710 -2;18747 -2;19199 -2;19233 -2;19727 -2;19769 -2;20206 -1;20245 -1;20464 -1;20512 -1;20657 -1;20676 -1;20711 -1;20748 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04076 P005.1756;16261 P005.1739;16348 P005.1693;16551 P005.1724;16618 P005.1694;17668 P005.1740;17699 P005.1697;17852 P005.1726;17874 P005.1698;18278 P005.1757;18308 P005.1701;18710 P005.1754;18747 P005.1702;19199 P005.1742;19233 P005.1705;19727 P005.1730;19769 P005.1706;18278 P005.1758;18308 P005.1709;18710 P005.1755;18747 P005.1710;19199 P005.1744;19233 P005.1713;19727 P005.1734;19769 P005.1714;20206 P005.1745;20245 P005.1717;20464 P005.1736;20512 P005.1718;20657 P005.1746;20676 P005.1721;20711 P005.1738;20748 P005.1722"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-513007) 16777216, degreeTerms% "04074 1;04076 -1;16261 -1;16348 -1;16551 -1;16618 -1;17668 -1;17699 -1;17852 -1;17874 -1;18278 -2;18308 -2;18710 -2;18747 -2;19199 -2;19233 -2;19727 -2;19769 -2;20206 -1;20245 -1;20464 -1;20512 -1;20657 -1;20676 -1;20711 -1;20748 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04074 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (5698696860199510223446241219997821) 494870511919497106673888984127504384, degreeTerms% "04074 1;04075 -1;16779 -1;16822 -1;17118 -1;17180 -1;18278 -2;18308 -2;18710 -2;18747 -2;19199 -1;19233 -1;19727 -1;19769 -1;19896 -1;19910 -1;19941 -1;19959 -1;20206 -2;20245 -2;20464 -2;20512 -2;20657 -1;20676 -1;20711 -1;20748 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04075 P005.1751;16779 P005.1752;16822 P005.1699;17118 P005.1727;17180 P005.1700;18278 P005.1757;18308 P005.1701;18710 P005.1754;18747 P005.1702;18278 P005.1748;18308 P005.1703;18710 P005.1729;18747 P005.1704;19199 P005.1742;19233 P005.1705;19727 P005.1730;19769 P005.1706;19896 P005.1753;19910 P005.1715;19941 P005.1735;19959 P005.1716;20206 P005.1745;20245 P005.1717;20464 P005.1736;20512 P005.1718;20206 P005.1750;20245 P005.1719;20464 P005.1737;20512 P005.1720;20657 P005.1746;20676 P005.1721;20711 P005.1738;20748 P005.1722"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (386397) 33554432, degreeTerms% "04074 1;04075 -1;16779 -1;16822 -1;17118 -1;17180 -1;18278 -2;18308 -2;18710 -2;18747 -2;19199 -1;19233 -1;19727 -1;19769 -1;19896 -1;19910 -1;19941 -1;19959 -1;20206 -2;20245 -2;20464 -2;20512 -2;20657 -1;20676 -1;20711 -1;20748 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01324 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1324795) 67108864, degreeTerms% "01324 1;01329 -1;04085 -1;04335 -1;05517 -1;06681 -1;05559 -1;06721 -1;08363 -1;09236 -1;07232 -1;07761 -1;09875 -1;10494 -1;09917 -1;10543 -1;11014 -1;11439 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01329 P002.0708;04085 P002.0711;04335 P002.0712;05517 P002.0713;06681 P002.0714;05559 P002.0715;06721 P002.0716;08363 P002.0717;09236 P002.0718;07232 P002.0719;07761 P002.0720;09875 P002.0721;10494 P002.0722;09917 P002.0723;10543 P002.0724;11014 P002.0725;11439 P002.0726"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01324 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-6697847) 67108864, degreeTerms% "01324 1;01328 -1;04228 -1;04335 -1;06227 -1;06681 -1;06269 -1;06721 -1;09104 -1;09236 -1;07576 -1;07761 -1;10287 -1;10494 -1;10318 -1;10543 -1;11214 -1;11439 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01328 P002.0708;04228 P002.0727;04335 P002.0712;06227 P002.0728;06681 P002.0714;06269 P002.0729;06721 P002.0716;09104 P002.0730;09236 P002.0718;07576 P002.0731;07761 P002.0720;10287 P002.0732;10494 P002.0722;10318 P002.0748;10543 P002.0724;11214 P002.0734;11439 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01324 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2873793) 67108864, degreeTerms% "01324 1;01327 -1;05007 -1;05517 -1;06227 -1;06681 -1;07435 -1;08363 -1;09104 -1;09236 -1;09753 -1;09875 -1;10287 -1;10494 -1;10945 -1;11014 -1;11214 -1;11439 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01327 P002.0708;05007 P002.0735;05517 P002.0713;06227 P002.0728;06681 P002.0714;07435 P002.0736;08363 P002.0717;09104 P002.0730;09236 P002.0718;09753 P002.0749;09875 P002.0721;10287 P002.0732;10494 P002.0722;10945 P002.0747;11014 P002.0725;11214 P002.0734;11439 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01324 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-990851) 33554432, degreeTerms% "01324 1;01326 -1;05025 -1;05559 -1;06269 -1;06721 -1;07435 -1;08363 -1;09104 -1;09236 -1;09769 -1;09917 -1;10318 -1;10543 -1;10945 -1;11014 -1;11214 -1;11439 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01326 P002.0708;05025 P002.0739;05559 P002.0715;06269 P002.0729;06721 P002.0716;07435 P002.0736;08363 P002.0717;09104 P002.0730;09236 P002.0718;09769 P002.0750;09917 P002.0723;10318 P002.0748;10543 P002.0724;10945 P002.0747;11014 P002.0725;11214 P002.0734;11439 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01324 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-13856399) 67108864, degreeTerms% "01324 1;01325 -1;07023 -1;07232 -1;07576 -1;07761 -1;09753 -1;09875 -1;10287 -1;10494 -1;09769 -1;09917 -1;10318 -1;10543 -1;10945 -1;11014 -1;11214 -1;11439 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01325 P002.0708;07023 P002.0741;07232 P002.0719;07576 P002.0731;07761 P002.0720;09753 P002.0749;09875 P002.0721;10287 P002.0732;10494 P002.0722;09769 P002.0750;09917 P002.0723;10318 P002.0748;10543 P002.0724;10945 P002.0747;11014 P002.0725;11214 P002.0734;11439 P002.0726"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04079 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-515581) 4194304, degreeTerms% "04079 1;04085 -1;15993 -1;16067 -1;16350 -1;16619 -1;16356 -1;16625 -1;17701 -1;17875 -1;16817 -1;17174 -1;18309 -1;18748 -1;18316 -1;18756 -1;19234 -1;19770 -1;16823 -1;17181 -1;18310 -1;18749 -1;18317 -1;18757 -1;19235 -1;19771 -1;19911 -1;19960 -1;20246 -1;20513 -1;20252 -1;20520 -1;20677 -1;20749 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04085 P002.0711;15993 P005.1691;16067 P005.1692;16350 P005.1693;16619 P005.1694;16356 P005.1695;16625 P005.1696;17701 P005.1697;17875 P005.1698;16817 P005.1699;17174 P005.1700;18309 P005.1701;18748 P005.1702;18316 P005.1703;18756 P005.1704;19234 P005.1705;19770 P005.1706;16823 P005.1707;17181 P005.1708;18310 P005.1709;18749 P005.1710;18317 P005.1711;18757 P005.1712;19235 P005.1713;19771 P005.1714;19911 P005.1715;19960 P005.1716;20246 P005.1717;20513 P005.1718;20252 P005.1719;20520 P005.1720;20677 P005.1721;20749 P005.1722"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04079 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1279470691038922411996194911755829083) 13856374333745918986868891555570122752, degreeTerms% "04079 1;04084 -1;16034 -1;16067 -1;16552 -1;16619 -1;16558 -1;16625 -1;17853 -1;17875 -1;17112 -1;17174 -1;18710 -1;18748 -1;18716 -1;18756 -1;19728 -1;19770 -1;17119 -1;17181 -1;18711 -1;18749 -1;18717 -1;18757 -1;19729 -1;19771 -1;19942 -1;19960 -1;20465 -1;20513 -1;20472 -1;20520 -1;20712 -1;20749 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04084 P002.0711;16034 P005.1723;16067 P005.1692;16552 P005.1724;16619 P005.1694;16558 P005.1725;16625 P005.1696;17853 P005.1726;17875 P005.1698;17112 P005.1727;17174 P005.1700;18710 P005.1728;18748 P005.1702;18716 P005.1759;18756 P005.1704;19728 P005.1730;19770 P005.1706;17119 P005.1731;17181 P005.1708;18711 P005.1732;18749 P005.1710;18717 P005.1733;18757 P005.1712;19729 P005.1734;19771 P005.1714;19942 P005.1760;19960 P005.1716;20465 P005.1736;20513 P005.1718;20472 P005.1737;20520 P005.1720;20712 P005.1738;20749 P005.1722"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04079 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2214917) 33554432, degreeTerms% "04079 1;04083 -1;16262 -1;16350 -1;16552 -1;16619 -1;17669 -1;17701 -1;17853 -1;17875 -1;18278 -1;18309 -1;18710 -1;18748 -1;19200 -1;19234 -1;19728 -1;19770 -1;18279 -1;18310 -1;18711 -1;18749 -1;19201 -1;19235 -1;19729 -1;19771 -1;20207 -1;20246 -1;20465 -1;20513 -1;20658 -1;20677 -1;20712 -1;20749 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04083 P002.0711;16262 P005.1739;16350 P005.1693;16552 P005.1724;16619 P005.1694;17669 P005.1740;17701 P005.1697;17853 P005.1726;17875 P005.1698;18278 P005.1741;18309 P005.1701;18710 P005.1728;18748 P005.1702;19200 P005.1742;19234 P005.1705;19728 P005.1730;19770 P005.1706;18279 P005.1743;18310 P005.1709;18711 P005.1732;18749 P005.1710;19201 P005.1744;19235 P005.1713;19729 P005.1734;19771 P005.1714;20207 P005.1745;20246 P005.1717;20465 P005.1736;20513 P005.1718;20658 P005.1746;20677 P005.1721;20712 P005.1738;20749 P005.1722"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04079 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3683811) 67108864, degreeTerms% "04079 1;04082 -1;16267 -1;16356 -1;16558 -1;16625 -1;17669 -1;17701 -1;17853 -1;17875 -1;18283 -1;18316 -1;18716 -1;18756 -1;19200 -1;19234 -1;19728 -1;19770 -1;18284 -1;18317 -1;18717 -1;18757 -1;19201 -1;19235 -1;19729 -1;19771 -1;20213 -1;20252 -1;20472 -1;20520 -1;20658 -1;20677 -1;20712 -1;20749 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04082 P002.0711;16267 P005.1747;16356 P005.1695;16558 P005.1725;16625 P005.1696;17669 P005.1740;17701 P005.1697;17853 P005.1726;17875 P005.1698;18283 P005.1761;18316 P005.1703;18716 P005.1759;18756 P005.1704;19200 P005.1742;19234 P005.1705;19728 P005.1730;19770 P005.1706;18284 P005.1749;18317 P005.1711;18717 P005.1733;18757 P005.1712;19201 P005.1744;19235 P005.1713;19729 P005.1734;19771 P005.1714;20213 P005.1750;20252 P005.1719;20472 P005.1737;20520 P005.1720;20658 P005.1746;20677 P005.1721;20712 P005.1738;20749 P005.1722"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.DegreeTransfer.Extensions.x4_126_3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04079 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-501839688827462412001212309565095203) 13856374333745918986868891555570122752, degreeTerms% "04079 1;04081 -1;16774 -1;16817 -1;17112 -1;17174 -1;18278 -1;18309 -1;18710 -1;18748 -1;18283 -1;18316 -1;18716 -1;18756 -1;19200 -1;19234 -1;19728 -1;19770 -1;19897 -1;19911 -1;19942 -1;19960 -1;20207 -1;20246 -1;20465 -1;20513 -1;20213 -1;20252 -1;20472 -1;20520 -1;20658 -1;20677 -1;20712 -1;20749 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04081 P002.0711;16774 P005.1752;16817 P005.1699;17112 P005.1727;17174 P005.1700;18278 P005.1741;18309 P005.1701;18710 P005.1728;18748 P005.1702;18283 P005.1761;18316 P005.1703;18716 P005.1759;18756 P005.1704;19200 P005.1742;19234 P005.1705;19728 P005.1730;19770 P005.1706;19897 P005.1762;19911 P005.1715;19942 P005.1760;19960 P005.1716;20207 P005.1745;20246 P005.1717;20465 P005.1736;20513 P005.1718;20213 P005.1750;20252 P005.1719;20472 P005.1737;20520 P005.1720;20658 P005.1746;20677 P005.1721;20712 P005.1738;20749 P005.1722"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows02496
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02512

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04079 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (539151) 8388608, degreeTerms% "04079 1;04080 -1;16780 -1;16823 -1;17119 -1;17181 -1;18279 -1;18310 -1;18711 -1;18749 -1;18284 -1;18317 -1;18717 -1;18757 -1;19201 -1;19235 -1;19729 -1;19771 -1;19897 -1;19911 -1;19942 -1;19960 -1;20207 -1;20246 -1;20465 -1;20513 -1;20213 -1;20252 -1;20472 -1;20520 -1;20658 -1;20677 -1;20712 -1;20749 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04080 P002.0711;16780 P005.1763;16823 P005.1707;17119 P005.1731;17181 P005.1708;18279 P005.1743;18310 P005.1709;18711 P005.1732;18749 P005.1710;18284 P005.1749;18317 P005.1711;18717 P005.1733;18757 P005.1712;19201 P005.1744;19235 P005.1713;19729 P005.1734;19771 P005.1714;19897 P005.1762;19911 P005.1715;19942 P005.1760;19960 P005.1716;20207 P005.1745;20246 P005.1717;20465 P005.1736;20513 P005.1718;20213 P005.1750;20252 P005.1719;20472 P005.1737;20520 P005.1720;20658 P005.1746;20677 P005.1721;20712 P005.1738;20749 P005.1722"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.DegreeTransfer.Extensions.x4_126_5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00491 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-740857) 67108864, degreeTerms% "00491 1;00492 -1;01350 -1;01736 -1;02579 -1;03161 -1;02716 -1;03244 -1;03135 -1;03618 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00492 P002.0695;01350 P002.0704;02579 P002.0705;02716 P002.0742;03135 P002.0707;01736 P002.0700;03161 P002.0701;03244 P002.0702;03618 P002.0703"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00491 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-439863) 33554432, degreeTerms% "00491 1;00494 -1;01344 -1;01736 -1;02570 -1;03161 -1;02705 -1;03244 -1;03128 -1;03618 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00494 P002.0695;01344 P002.0696;02570 P002.0697;02705 P002.0698;03128 P002.0699;01736 P002.0700;03161 P002.0701;03244 P002.0702;03618 P002.0703"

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
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00491 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (214171) 33554432, degreeTerms% "00491 1;00504 -1;01298 -1;02579 -1;02570 -1;03161 -1;01715 -1;03135 -1;03128 -1;03618 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00504 P002.0695;01298 P002.0708;01715 P002.0709;02570 P002.0697;03128 P002.0699;02579 P002.0705;03135 P002.0707;03161 P002.0701;03618 P002.0703"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (0, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00491 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1674051) 33554432, degreeTerms% "00491 1;00497 -1;01435 -1;02716 -1;02705 -1;03244 -1;01715 -1;03135 -1;03128 -1;03618 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00497 P002.0695;01435 P002.0710;01715 P002.0709;02705 P002.0698;03128 P002.0699;02716 P002.0742;03135 P002.0707;03244 P002.0702;03618 P002.0703"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01345 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-719853) 33554432, degreeTerms% "01345 1;01350 -1;04091 -1;04341 -1;05524 -1;06688 -1;05580 -1;06734 -1;08377 -1;09264 -1;07262 -1;07807 -1;09896 -1;10522 -1;09945 -1;10578 -1;11039 -1;11446 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01350 P002.0708;04091 P002.0711;04341 P002.0712;05524 P002.0713;06688 P002.0714;05580 P002.0715;06734 P002.0716;08377 P002.0717;09264 P002.0718;07262 P002.0719;07807 P002.0720;09896 P002.0721;10522 P002.0722;09945 P002.0723;10578 P002.0724;11039 P002.0725;11446 P002.0726"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01345 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-558775) 8388608, degreeTerms% "01345 1;01349 -1;04233 -1;04341 -1;06234 -1;06688 -1;06290 -1;06734 -1;09117 -1;09264 -1;07611 -1;07807 -1;10299 -1;10522 -1;10353 -1;10578 -1;11221 -1;11446 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01349 P002.0708;04233 P002.0760;04341 P002.0712;06234 P002.0728;06688 P002.0714;06290 P002.0729;06734 P002.0716;09117 P002.0730;09264 P002.0718;07611 P002.0764;07807 P002.0720;10299 P002.0732;10522 P002.0722;10353 P002.0733;10578 P002.0724;11221 P002.0734;11446 P002.0726"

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
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01345 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (7147) 33554432, degreeTerms% "01345 1;01348 -1;04999 -1;05524 -1;06234 -1;06688 -1;07417 -1;08377 -1;09117 -1;09264 -1;09750 -1;09896 -1;10299 -1;10522 -1;10942 -1;11039 -1;11221 -1;11446 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01348 P002.0708;04999 P002.0751;05524 P002.0713;06234 P002.0728;06688 P002.0714;07417 P002.0736;08377 P002.0717;09117 P002.0730;09264 P002.0718;09750 P002.0737;09896 P002.0721;10299 P002.0732;10522 P002.0722;10942 P002.0738;11039 P002.0725;11221 P002.0734;11446 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01345 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2384097) 67108864, degreeTerms% "01345 1;01347 -1;05043 -1;05580 -1;06290 -1;06734 -1;07417 -1;08377 -1;09117 -1;09264 -1;09791 -1;09945 -1;10353 -1;10578 -1;10942 -1;11039 -1;11221 -1;11446 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01347 P002.0708;05043 P002.0739;05580 P002.0715;06290 P002.0729;06734 P002.0716;07417 P002.0736;08377 P002.0717;09117 P002.0730;09264 P002.0718;09791 P002.0740;09945 P002.0723;10353 P002.0733;10578 P002.0724;10942 P002.0738;11039 P002.0725;11221 P002.0734;11446 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01345 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2393287) 16777216, degreeTerms% "01345 1;01346 -1;07056 -1;07262 -1;07611 -1;07807 -1;09750 -1;09896 -1;10299 -1;10522 -1;09791 -1;09945 -1;10353 -1;10578 -1;10942 -1;11039 -1;11221 -1;11446 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01346 P002.0708;07056 P002.0741;07262 P002.0719;07611 P002.0764;07807 P002.0720;09750 P002.0737;09896 P002.0721;10299 P002.0732;10522 P002.0722;09791 P002.0740;09945 P002.0723;10353 P002.0733;10578 P002.0724;10942 P002.0738;11039 P002.0725;11221 P002.0734;11446 P002.0726"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04086 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-248093223292716351966524139189719497) 6928187166872959493434445777785061376, degreeTerms% "04086 1;04091 -1;15994 -1;16068 -1;16351 -1;16620 -1;16359 -1;16627 -1;17703 -1;17879 -1;16824 -2;17183 -2;18313 -2;18753 -2;18321 -2;18762 -2;19239 -2;19776 -2;19913 -1;19963 -1;20249 -1;20517 -1;20256 -1;20525 -1;20681 -1;20750 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04091 P002.0711;15994 P005.1691;16068 P005.1692;16351 P005.1693;16620 P005.1694;16359 P005.1695;16627 P005.1696;17703 P005.1697;17879 P005.1698;16824 P005.1699;17183 P005.1700;18313 P005.1701;18753 P005.1702;18321 P005.1703;18762 P005.1704;19239 P005.1705;19776 P005.1706;16824 P005.1707;17183 P005.1708;18313 P005.1709;18753 P005.1710;18321 P005.1711;18762 P005.1712;19239 P005.1713;19776 P005.1714;19913 P005.1715;19963 P005.1716;20249 P005.1717;20517 P005.1718;20256 P005.1719;20525 P005.1720;20681 P005.1721;20750 P005.1722"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04086 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (213038404224986638999799045609844013) 6928187166872959493434445777785061376, degreeTerms% "04086 1;04090 -1;16035 -1;16068 -1;16553 -1;16620 -1;16561 -1;16627 -1;17855 -1;17879 -1;17121 -2;17183 -2;18713 -2;18753 -2;18722 -2;18762 -2;19734 -2;19776 -2;19945 -1;19963 -1;20469 -1;20517 -1;20477 -1;20525 -1;20713 -1;20750 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04090 P002.0711;16035 P005.1723;16068 P005.1692;16553 P005.1724;16620 P005.1694;16561 P005.1725;16627 P005.1696;17855 P005.1726;17879 P005.1698;17121 P005.1727;17183 P005.1700;18713 P005.1728;18753 P005.1702;18722 P005.1729;18762 P005.1704;19734 P005.1730;19776 P005.1706;17121 P005.1731;17183 P005.1708;18713 P005.1732;18753 P005.1710;18722 P005.1733;18762 P005.1712;19734 P005.1734;19776 P005.1714;19945 P005.1735;19963 P005.1716;20469 P005.1736;20517 P005.1718;20477 P005.1737;20525 P005.1720;20713 P005.1738;20750 P005.1722"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04086 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1336098505327440363658655048346080975) 13856374333745918986868891555570122752, degreeTerms% "04086 1;04089 -1;16263 -1;16351 -1;16553 -1;16620 -1;17670 -1;17703 -1;17855 -1;17879 -1;18280 -2;18313 -2;18713 -2;18753 -2;19205 -2;19239 -2;19734 -2;19776 -2;20210 -1;20249 -1;20469 -1;20517 -1;20662 -1;20681 -1;20713 -1;20750 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04089 P002.0711;16263 P005.1739;16351 P005.1693;16553 P005.1724;16620 P005.1694;17670 P005.1740;17703 P005.1697;17855 P005.1726;17879 P005.1698;18280 P005.1741;18313 P005.1701;18713 P005.1728;18753 P005.1702;19205 P005.1742;19239 P005.1705;19734 P005.1730;19776 P005.1706;18280 P005.1743;18313 P005.1709;18713 P005.1732;18753 P005.1710;19205 P005.1744;19239 P005.1713;19734 P005.1734;19776 P005.1714;20210 P005.1745;20249 P005.1717;20469 P005.1736;20517 P005.1718;20662 P005.1746;20681 P005.1721;20713 P005.1738;20750 P005.1722"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04086 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (585747) 67108864, degreeTerms% "04086 1;04088 -1;16270 -1;16359 -1;16561 -1;16627 -1;17670 -1;17703 -1;17855 -1;17879 -1;18288 -2;18321 -2;18722 -2;18762 -2;19205 -2;19239 -2;19734 -2;19776 -2;20217 -1;20256 -1;20477 -1;20525 -1;20662 -1;20681 -1;20713 -1;20750 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04088 P002.0711;16270 P005.1747;16359 P005.1695;16561 P005.1725;16627 P005.1696;17670 P005.1740;17703 P005.1697;17855 P005.1726;17879 P005.1698;18288 P005.1748;18321 P005.1703;18722 P005.1729;18762 P005.1704;19205 P005.1742;19239 P005.1705;19734 P005.1730;19776 P005.1706;18288 P005.1749;18321 P005.1711;18722 P005.1733;18762 P005.1712;19205 P005.1744;19239 P005.1713;19734 P005.1734;19776 P005.1714;20217 P005.1750;20256 P005.1719;20477 P005.1737;20525 P005.1720;20662 P005.1746;20681 P005.1721;20713 P005.1738;20750 P005.1722"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.DegreeTransfer.Extensions.x4_126_3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04086 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (973524830441891945557758095306739001) 13856374333745918986868891555570122752, degreeTerms% "04086 1;04087 -1;16781 -1;16824 -1;17121 -1;17183 -1;18280 -1;18313 -1;18713 -1;18753 -1;18288 -1;18321 -1;18722 -1;18762 -1;19205 -1;19239 -1;19734 -1;19776 -1;19899 -1;19913 -1;19945 -1;19963 -1;20210 -1;20249 -1;20469 -1;20517 -1;20217 -1;20256 -1;20477 -1;20525 -1;20662 -1;20681 -1;20713 -1;20750 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04087 P005.1751;16781 P005.1752;16824 P005.1699;17121 P005.1727;17183 P005.1700;18280 P005.1741;18313 P005.1701;18713 P005.1728;18753 P005.1702;18288 P005.1748;18321 P005.1703;18722 P005.1729;18762 P005.1704;19205 P005.1742;19239 P005.1705;19734 P005.1730;19776 P005.1706;19899 P005.1753;19913 P005.1715;19945 P005.1735;19963 P005.1716;20210 P005.1745;20249 P005.1717;20469 P005.1736;20517 P005.1718;20217 P005.1750;20256 P005.1719;20477 P005.1737;20525 P005.1720;20662 P005.1746;20681 P005.1721;20713 P005.1738;20750 P005.1722"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (4714955) 67108864, degreeTerms% "04086 1;04087 -1;16781 -1;16824 -1;17121 -1;17183 -1;18280 -1;18313 -1;18713 -1;18753 -1;18288 -1;18321 -1;18722 -1;18762 -1;19205 -1;19239 -1;19734 -1;19776 -1;19899 -1;19913 -1;19945 -1;19963 -1;20210 -1;20249 -1;20469 -1;20517 -1;20217 -1;20256 -1;20477 -1;20525 -1;20662 -1;20681 -1;20713 -1;20750 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02512
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02528

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00515 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (449061) 8388608, degreeTerms% "00515 1;00516 -1;01371 -1;01749 -1;02618 -1;03196 -1;02673 -1;03190 -1;03185 -1;03634 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00516 P002.0695;01371 P002.0752;02673 P002.0705;02618 P002.0706;03185 P002.0753;01749 P002.0700;03190 P002.0701;03196 P002.0754;03634 P002.0703"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00515 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (59133) 4194304, degreeTerms% "00515 1;00518 -1;01365 -1;01749 -1;02667 -1;03196 -1;02612 -1;03190 -1;03178 -1;03634 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00518 P002.0695;01365 P002.0696;02612 P002.0697;02667 P002.0755;03178 P002.0699;01749 P002.0700;03190 P002.0701;03196 P002.0754;03634 P002.0703"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00515 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (6719873) 67108864, degreeTerms% "00515 1;00520 -1;01360 -1;02618 -1;02667 -1;03196 -1;01743 -1;03185 -1;03178 -1;03634 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00520 P002.0695;01360 P002.0756;01743 P002.0709;02667 P002.0755;03178 P002.0699;02618 P002.0706;03185 P002.0753;03196 P002.0754;03634 P002.0703"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨30, (0, 2), (1, 3), #[0, 0, 0, 2]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00515 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (2756389) 67108864, degreeTerms% "00515 1;00523 -1;01356 -1;02673 -1;02612 -1;03190 -1;01743 -1;03185 -1;03178 -1;03634 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00523 P002.0757;01356 P002.0708;01743 P002.0709;02612 P002.0697;03178 P002.0699;02673 P002.0705;03185 P002.0753;03190 P002.0701;03634 P002.0703"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00030.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01366 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3117215) 67108864, degreeTerms% "01366 1;01371 -1;04097 -1;04348 -1;05538 -1;06702 -1;05566 -1;06728 -1;08391 -1;09271 -1;07268 -1;07814 -1;09903 -1;10529 -1;09938 -1;10571 -1;11046 -1;11453 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01371 P002.0708;04097 P002.0711;04348 P002.0712;05538 P002.0713;06702 P002.0714;05566 P002.0715;06728 P002.0716;08391 P002.0717;09271 P002.0718;07268 P002.0719;07814 P002.0720;09903 P002.0721;10529 P002.0722;09938 P002.0723;10571 P002.0724;11046 P002.0725;11453 P002.0726"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01366 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-6650027) 67108864, degreeTerms% "01366 1;01370 -1;04237 -1;04348 -1;06248 -1;06702 -1;06276 -1;06728 -1;09124 -1;09271 -1;07615 -1;07814 -1;10306 -1;10529 -1;10346 -1;10571 -1;11228 -1;11453 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01370 P002.0708;04237 P005.1764;04348 P002.0712;06248 P002.0728;06702 P002.0714;06276 P002.0729;06728 P002.0716;09124 P002.0730;09271 P002.0718;07615 P005.1765;07814 P002.0720;10306 P002.0732;10529 P002.0722;10346 P002.0733;10571 P002.0724;11228 P002.0734;11453 P002.0726"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01366 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-805123) 67108864, degreeTerms% "01366 1;01369 -1;05011 -1;05538 -1;06248 -1;06702 -1;07429 -1;08391 -1;09124 -1;09271 -1;09757 -1;09903 -1;10306 -1;10529 -1;10952 -1;11046 -1;11228 -1;11453 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01369 P002.0708;05011 P002.0751;05538 P002.0713;06248 P002.0728;06702 P002.0714;07429 P002.0736;08391 P002.0717;09124 P002.0730;09271 P002.0718;09757 P002.0758;09903 P002.0721;10306 P002.0732;10529 P002.0722;10952 P002.0738;11046 P002.0725;11228 P002.0734;11453 P002.0726"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01366 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-7173313) 67108864, degreeTerms% "01366 1;01368 -1;05029 -1;05566 -1;06276 -1;06728 -1;07429 -1;08391 -1;09124 -1;09271 -1;09784 -1;09938 -1;10346 -1;10571 -1;10952 -1;11046 -1;11228 -1;11453 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01368 P002.0708;05029 P005.1766;05566 P002.0715;06276 P002.0729;06728 P002.0716;07429 P002.0736;08391 P002.0717;09124 P002.0730;09271 P002.0718;09784 P002.0759;09938 P002.0723;10346 P002.0733;10571 P002.0724;10952 P002.0738;11046 P002.0725;11228 P002.0734;11453 P002.0726"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 2), (1, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01366 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-9411751) 33554432, degreeTerms% "01366 1;01367 -1;07063 -1;07268 -1;07615 -1;07814 -1;09757 -1;09903 -1;10306 -1;10529 -1;09784 -1;09938 -1;10346 -1;10571 -1;10952 -1;11046 -1;11228 -1;11453 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01367 P002.0708;07063 P002.0741;07268 P002.0719;07615 P005.1765;07814 P002.0720;09757 P002.0758;09903 P002.0721;10306 P002.0732;10529 P002.0722;09784 P002.0759;09938 P002.0723;10346 P002.0733;10571 P002.0724;10952 P002.0738;11046 P002.0725;11228 P002.0734;11453 P002.0726"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04092 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1401285918283083279584901319067) 10141204801825835211973625643008, degreeTerms% "04092 1;04097 -1;15995 -1;16069 -1;16353 -1;16622 -1;16357 -1;16626 -1;17705 -1;17880 -1;16825 -2;17184 -2;18314 -2;18754 -2;18320 -2;18761 -2;19240 -2;19777 -2;19914 -1;19964 -1;20250 -1;20518 -1;20255 -1;20524 -1;20682 -1;20751 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04097 P002.0711;15995 P005.1691;16069 P005.1692;16353 P005.1693;16622 P005.1694;16357 P005.1695;16626 P005.1696;17705 P005.1697;17880 P005.1698;16825 P005.1699;17184 P005.1700;18314 P005.1701;18754 P005.1702;18320 P005.1703;18761 P005.1704;19240 P005.1705;19777 P005.1706;16825 P005.1707;17184 P005.1708;18314 P005.1709;18754 P005.1710;18320 P005.1711;18761 P005.1712;19240 P005.1713;19777 P005.1714;19914 P005.1715;19964 P005.1716;20250 P005.1717;20518 P005.1718;20255 P005.1719;20524 P005.1720;20682 P005.1721;20751 P005.1722"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04092 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (14087704943387243701646658595) 5070602400912917605986812821504, degreeTerms% "04092 1;04096 -1;16036 -1;16069 -1;16555 -1;16622 -1;16559 -1;16626 -1;17856 -1;17880 -1;17122 -2;17184 -2;18714 -2;18754 -2;18721 -2;18761 -2;19735 -2;19777 -2;19946 -1;19964 -1;20470 -1;20518 -1;20476 -1;20524 -1;20714 -1;20751 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04096 P002.0711;16036 P005.1723;16069 P005.1692;16555 P005.1724;16622 P005.1694;16559 P005.1725;16626 P005.1696;17856 P005.1726;17880 P005.1698;17122 P005.1727;17184 P005.1700;18714 P005.1728;18754 P005.1702;18721 P005.1729;18761 P005.1704;19735 P005.1730;19777 P005.1706;17122 P005.1731;17184 P005.1708;18714 P005.1732;18754 P005.1710;18721 P005.1733;18761 P005.1712;19735 P005.1734;19777 P005.1714;19946 P005.1735;19964 P005.1716;20470 P005.1736;20518 P005.1718;20476 P005.1737;20524 P005.1720;20714 P005.1738;20751 P005.1722"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04092 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-6247337391244393716114782762689) 141976867225561692967630759002112, degreeTerms% "04092 1;04095 -1;16265 -1;16353 -1;16555 -1;16622 -1;17671 -1;17705 -1;17856 -1;17880 -1;18281 -2;18314 -2;18714 -2;18754 -2;19206 -2;19240 -2;19735 -2;19777 -2;20211 -1;20250 -1;20470 -1;20518 -1;20663 -1;20682 -1;20714 -1;20751 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04095 P002.0711;16265 P005.1739;16353 P005.1693;16555 P005.1724;16622 P005.1694;17671 P005.1740;17705 P005.1697;17856 P005.1726;17880 P005.1698;18281 P005.1741;18314 P005.1701;18714 P005.1728;18754 P005.1702;19206 P005.1742;19240 P005.1705;19735 P005.1730;19777 P005.1706;18281 P005.1743;18314 P005.1709;18714 P005.1732;18754 P005.1710;19206 P005.1744;19240 P005.1713;19735 P005.1734;19777 P005.1714;20211 P005.1745;20250 P005.1717;20470 P005.1736;20518 P005.1718;20663 P005.1746;20682 P005.1721;20714 P005.1738;20751 P005.1722"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04092 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (473557) 16777216, degreeTerms% "04092 1;04094 -1;16268 -1;16357 -1;16559 -1;16626 -1;17671 -1;17705 -1;17856 -1;17880 -1;18287 -2;18320 -2;18721 -2;18761 -2;19206 -2;19240 -2;19735 -2;19777 -2;20216 -1;20255 -1;20476 -1;20524 -1;20663 -1;20682 -1;20714 -1;20751 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04094 P002.0711;16268 P005.1747;16357 P005.1695;16559 P005.1725;16626 P005.1696;17671 P005.1740;17705 P005.1697;17856 P005.1726;17880 P005.1698;18287 P005.1748;18320 P005.1703;18721 P005.1729;18761 P005.1704;19206 P005.1742;19240 P005.1705;19735 P005.1730;19777 P005.1706;18287 P005.1749;18320 P005.1711;18721 P005.1733;18761 P005.1712;19206 P005.1744;19240 P005.1713;19735 P005.1734;19777 P005.1714;20216 P005.1750;20255 P005.1719;20476 P005.1737;20524 P005.1720;20663 P005.1746;20682 P005.1721;20714 P005.1738;20751 P005.1722"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.DegreeTransfer.Extensions.x4_126_3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04092 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (8347653) 67108864, degreeTerms% "04092 1;04093 -1;16782 -1;16825 -1;17122 -1;17184 -1;18281 -1;18314 -1;18714 -1;18754 -1;18287 -1;18320 -1;18721 -1;18761 -1;19206 -1;19240 -1;19735 -1;19777 -1;19900 -1;19914 -1;19946 -1;19964 -1;20211 -1;20250 -1;20470 -1;20518 -1;20216 -1;20255 -1;20476 -1;20524 -1;20663 -1;20682 -1;20714 -1;20751 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04093 P005.1751;16782 P005.1752;16825 P005.1699;17122 P005.1727;17184 P005.1700;18281 P005.1741;18314 P005.1701;18714 P005.1728;18754 P005.1702;18287 P005.1748;18320 P005.1703;18721 P005.1729;18761 P005.1704;19206 P005.1742;19240 P005.1705;19735 P005.1730;19777 P005.1706;19900 P005.1753;19914 P005.1715;19946 P005.1735;19964 P005.1716;20211 P005.1745;20250 P005.1717;20470 P005.1736;20518 P005.1718;20216 P005.1750;20255 P005.1719;20476 P005.1737;20524 P005.1720;20663 P005.1746;20682 P005.1721;20714 P005.1738;20751 P005.1722"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (8347653) 67108864, degreeTerms% "04092 1;04093 -1;16782 -1;16825 -1;17122 -1;17184 -1;18281 -1;18314 -1;18714 -1;18754 -1;18287 -1;18320 -1;18721 -1;18761 -1;19206 -1;19240 -1;19735 -1;19777 -1;19900 -1;19914 -1;19946 -1;19964 -1;20211 -1;20250 -1;20470 -1;20518 -1;20216 -1;20255 -1;20476 -1;20524 -1;20663 -1;20682 -1;20714 -1;20751 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01383 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (886365) 67108864, degreeTerms% "01383 1;01387 -1;04103 -1;04353 -1;05622 -2;06746 -2;08423 -1;09277 -1;07220 -1;07754 -1;09952 -2;10585 -2;11052 -1;11459 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01387 P002.0708;04103 P002.0711;04353 P002.0712;05622 P002.0713;06746 P002.0714;05622 P002.0715;06746 P002.0716;08423 P002.0717;09277 P002.0718;07220 P002.0719;07754 P002.0720;09952 P002.0721;10585 P002.0722;09952 P002.0723;10585 P002.0724;11052 P002.0725;11459 P002.0726"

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

end EN.Certificate.ReplayDegreeRows.Rows02528
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows02544

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01383 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-6855331) 67108864, degreeTerms% "01383 1;01386 -1;04250 -1;04353 -1;06304 -2;06746 -2;09129 -1;09277 -1;07569 -1;07754 -1;10313 -2;10585 -2;11234 -1;11459 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01386 P002.0708;04250 P002.0727;04353 P002.0712;06304 P002.0728;06746 P002.0714;06304 P002.0729;06746 P002.0716;09129 P002.0730;09277 P002.0718;07569 P002.0731;07754 P002.0720;10313 P002.0732;10585 P002.0722;10313 P002.0748;10585 P002.0724;11234 P002.0734;11459 P002.0726"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01383 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-110277) 67108864, degreeTerms% "01383 1;01385 -1;05050 -1;05622 -1;06304 -1;06746 -1;07472 -1;08423 -1;09129 -1;09277 -1;09764 -1;09952 -1;10313 -1;10585 -1;10961 -1;11052 -1;11234 -1;11459 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01385 P002.0745;05050 P002.0735;05622 P002.0713;06304 P002.0728;06746 P002.0714;07472 P002.0736;08423 P002.0717;09129 P002.0730;09277 P002.0718;09764 P002.0749;09952 P002.0721;10313 P002.0732;10585 P002.0722;10961 P002.0747;11052 P002.0725;11234 P002.0734;11459 P002.0726"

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

noncomputable def row2 : WeightedRow := ⟨mkRat (-110277) 67108864, degreeTerms% "01383 1;01385 -1;05050 -1;05622 -1;06304 -1;06746 -1;07472 -1;08423 -1;09129 -1;09277 -1;09764 -1;09952 -1;10313 -1;10585 -1;10961 -1;11052 -1;11234 -1;11459 -1"⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨62, (0, 4), (0, 4), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01383 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2581357) 16777216, degreeTerms% "01383 1;01384 -1;07016 -1;07220 -1;07569 -1;07754 -1;09764 -2;09952 -2;10313 -2;10585 -2;10961 -1;11052 -1;11234 -1;11459 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01384 P002.0708;07016 P002.0741;07220 P002.0719;07569 P002.0731;07754 P002.0720;09764 P002.0749;09952 P002.0721;10313 P002.0732;10585 P002.0722;09764 P002.0750;09952 P002.0723;10313 P002.0748;10585 P002.0724;10961 P002.0747;11052 P002.0725;11234 P002.0734;11459 P002.0726"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04098 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-119165) 8388608, degreeTerms% "04098 1;04103 -1;15996 -1;16070 -1;16365 -2;16629 -2;17710 -1;17881 -1;16815 -1;17173 -1;18322 -2;18763 -2;19241 -1;19778 -1;16827 -1;17186 -1;18328 -2;18770 -2;19246 -1;19784 -1;19915 -1;19965 -1;20257 -2;20526 -2;20683 -1;20752 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04103 P002.0711;15996 P005.1691;16070 P005.1692;16365 P005.1693;16629 P005.1694;16365 P005.1695;16629 P005.1696;17710 P005.1697;17881 P005.1698;16815 P005.1699;17173 P005.1700;18322 P005.1701;18763 P005.1702;18322 P005.1703;18763 P005.1704;19241 P005.1705;19778 P005.1706;16827 P005.1707;17186 P005.1708;18328 P005.1709;18770 P005.1710;18328 P005.1711;18770 P005.1712;19246 P005.1713;19784 P005.1714;19915 P005.1715;19965 P005.1716;20257 P005.1717;20526 P005.1718;20257 P005.1719;20526 P005.1720;20683 P005.1721;20752 P005.1722"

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
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04098 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-631) 65536, degreeTerms% "04098 1;04102 -1;16038 -1;16070 -1;16563 -2;16629 -2;17857 -1;17881 -1;17111 -1;17173 -1;18715 -2;18763 -2;19736 -1;19778 -1;17124 -1;17186 -1;18723 -2;18770 -2;19742 -1;19784 -1;19940 -1;19965 -1;20478 -2;20526 -2;20715 -1;20752 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04102 P002.0711;16038 P005.1723;16070 P005.1692;16563 P005.1724;16629 P005.1694;16563 P005.1725;16629 P005.1696;17857 P005.1726;17881 P005.1698;17111 P005.1727;17173 P005.1700;18715 P005.1728;18763 P005.1702;18715 P005.1759;18763 P005.1704;19736 P005.1730;19778 P005.1706;17124 P005.1731;17186 P005.1708;18723 P005.1732;18770 P005.1710;18723 P005.1767;18770 P005.1712;19742 P005.1734;19784 P005.1714;19940 P005.1760;19965 P005.1716;20478 P005.1736;20526 P005.1718;20478 P005.1737;20526 P005.1720;20715 P005.1738;20752 P005.1722"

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
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04098 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1574531) 33554432, degreeTerms% "04098 1;04101 -1;16271 -1;16365 -1;16563 -1;16629 -1;17672 -1;17710 -1;17857 -1;17881 -1;18282 -1;18322 -1;18715 -1;18763 -1;19207 -1;19241 -1;19736 -1;19778 -1;18289 -1;18328 -1;18723 -1;18770 -1;19212 -1;19246 -1;19742 -1;19784 -1;20218 -1;20257 -1;20478 -1;20526 -1;20664 -1;20683 -1;20715 -1;20752 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04101 P005.1756;16271 P005.1739;16365 P005.1693;16563 P005.1724;16629 P005.1694;17672 P005.1740;17710 P005.1697;17857 P005.1726;17881 P005.1698;18282 P005.1741;18322 P005.1701;18715 P005.1728;18763 P005.1702;19207 P005.1742;19241 P005.1705;19736 P005.1730;19778 P005.1706;18289 P005.1743;18328 P005.1709;18723 P005.1732;18770 P005.1710;19212 P005.1744;19246 P005.1713;19742 P005.1734;19784 P005.1714;20218 P005.1745;20257 P005.1717;20478 P005.1736;20526 P005.1718;20664 P005.1746;20683 P005.1721;20715 P005.1738;20752 P005.1722"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-1574531) 33554432, degreeTerms% "04098 1;04101 -1;16271 -1;16365 -1;16563 -1;16629 -1;17672 -1;17710 -1;17857 -1;17881 -1;18282 -1;18322 -1;18715 -1;18763 -1;19207 -1;19241 -1;19736 -1;19778 -1;18289 -1;18328 -1;18723 -1;18770 -1;19212 -1;19246 -1;19742 -1;19784 -1;20218 -1;20257 -1;20478 -1;20526 -1;20664 -1;20683 -1;20715 -1;20752 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04098 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1262456682616719137945440273047179729) 24288266630011289939358529204009304064, degreeTerms% "04098 1;04100 -1;16773 -1;16815 -1;17111 -1;17173 -1;18282 -2;18322 -2;18715 -2;18763 -2;19207 -1;19241 -1;19736 -1;19778 -1;19895 -1;19915 -1;19940 -1;19965 -1;20218 -2;20257 -2;20478 -2;20526 -2;20664 -1;20683 -1;20715 -1;20752 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04100 P002.0711;16773 P005.1752;16815 P005.1699;17111 P005.1727;17173 P005.1700;18282 P005.1741;18322 P005.1701;18715 P005.1728;18763 P005.1702;18282 P005.1761;18322 P005.1703;18715 P005.1759;18763 P005.1704;19207 P005.1742;19241 P005.1705;19736 P005.1730;19778 P005.1706;19895 P005.1762;19915 P005.1715;19940 P005.1760;19965 P005.1716;20218 P005.1745;20257 P005.1717;20478 P005.1736;20526 P005.1718;20218 P005.1750;20257 P005.1719;20478 P005.1737;20526 P005.1720;20664 P005.1746;20683 P005.1721;20715 P005.1738;20752 P005.1722"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04098 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2601747) 67108864, degreeTerms% "04098 1;04099 -1;16784 -1;16827 -1;17124 -1;17186 -1;18289 -2;18328 -2;18723 -2;18770 -2;19212 -1;19246 -1;19742 -1;19784 -1;19895 -1;19915 -1;19940 -1;19965 -1;20218 -2;20257 -2;20478 -2;20526 -2;20664 -1;20683 -1;20715 -1;20752 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04099 P002.0711;16784 P005.1763;16827 P005.1707;17124 P005.1731;17186 P005.1708;18289 P005.1743;18328 P005.1709;18723 P005.1732;18770 P005.1710;18289 P005.1768;18328 P005.1711;18723 P005.1767;18770 P005.1712;19212 P005.1744;19246 P005.1713;19742 P005.1734;19784 P005.1714;19895 P005.1762;19915 P005.1715;19940 P005.1760;19965 P005.1716;20218 P005.1745;20257 P005.1717;20478 P005.1736;20526 P005.1718;20218 P005.1750;20257 P005.1719;20478 P005.1737;20526 P005.1720;20664 P005.1746;20683 P005.1721;20715 P005.1738;20752 P005.1722"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.DegreeTransfer.Extensions.x4_126_5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04104 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-5443713) 67108864, degreeTerms% "04104 1;04108 -1;15997 -1;16071 -1;16366 -2;16630 -2;17711 -1;17882 -1;16818 -2;17175 -2;18323 -4;18764 -4;19242 -2;19779 -2;19916 -1;19966 -1;20258 -2;20527 -2;20684 -1;20753 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04108 P002.0711;15997 P005.1691;16071 P005.1692;16366 P005.1693;16630 P005.1694;16366 P005.1695;16630 P005.1696;17711 P005.1697;17882 P005.1698;16818 P005.1699;17175 P005.1700;18323 P005.1701;18764 P005.1702;18323 P005.1703;18764 P005.1704;19242 P005.1705;19779 P005.1706;16818 P005.1707;17175 P005.1708;18323 P005.1709;18764 P005.1710;18323 P005.1711;18764 P005.1712;19242 P005.1713;19779 P005.1714;19916 P005.1715;19966 P005.1716;20258 P005.1717;20527 P005.1718;20258 P005.1719;20527 P005.1720;20684 P005.1721;20753 P005.1722"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_126_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04104 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-374367861610513466066210656315501187) 6928187166872959493434445777785061376, degreeTerms% "04104 1;04107 -1;16039 -1;16071 -1;16564 -2;16630 -2;17858 -1;17882 -1;17113 -2;17175 -2;18717 -4;18764 -4;19737 -2;19779 -2;19941 -1;19966 -1;20479 -2;20527 -2;20716 -1;20753 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04107 P002.0711;16039 P005.1723;16071 P005.1692;16564 P005.1724;16630 P005.1694;16564 P005.1725;16630 P005.1696;17858 P005.1726;17882 P005.1698;17113 P005.1727;17175 P005.1700;18717 P005.1728;18764 P005.1702;18717 P005.1759;18764 P005.1704;19737 P005.1730;19779 P005.1706;17113 P005.1731;17175 P005.1708;18717 P005.1732;18764 P005.1710;18717 P005.1767;18764 P005.1712;19737 P005.1734;19779 P005.1714;19941 P005.1760;19966 P005.1716;20479 P005.1736;20527 P005.1718;20479 P005.1737;20527 P005.1720;20716 P005.1738;20753 P005.1722"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_126_1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04104 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-343955) 8388608, degreeTerms% "04104 1;04106 -1;16272 -1;16366 -1;16564 -1;16630 -1;17673 -1;17711 -1;17858 -1;17882 -1;18284 -2;18323 -2;18717 -2;18764 -2;19208 -2;19242 -2;19737 -2;19779 -2;20219 -1;20258 -1;20479 -1;20527 -1;20665 -1;20684 -1;20716 -1;20753 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04106 P005.1756;16272 P005.1739;16366 P005.1693;16564 P005.1724;16630 P005.1694;17673 P005.1740;17711 P005.1697;17858 P005.1726;17882 P005.1698;18284 P005.1741;18323 P005.1701;18717 P005.1728;18764 P005.1702;19208 P005.1742;19242 P005.1705;19737 P005.1730;19779 P005.1706;18284 P005.1743;18323 P005.1709;18717 P005.1732;18764 P005.1710;19208 P005.1744;19242 P005.1713;19737 P005.1734;19779 P005.1714;20219 P005.1745;20258 P005.1717;20479 P005.1736;20527 P005.1718;20665 P005.1746;20684 P005.1721;20716 P005.1738;20753 P005.1722"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_126_2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-343955) 8388608, degreeTerms% "04104 1;04106 -1;16272 -1;16366 -1;16564 -1;16630 -1;17673 -1;17711 -1;17858 -1;17882 -1;18284 -2;18323 -2;18717 -2;18764 -2;19208 -2;19242 -2;19737 -2;19779 -2;20219 -1;20258 -1;20479 -1;20527 -1;20665 -1;20684 -1;20716 -1;20753 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨126, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04104 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (580529947144434440013784718371504685) 13856374333745918986868891555570122752, degreeTerms% "04104 1;04105 -1;16775 -1;16818 -1;17113 -1;17175 -1;18284 -2;18323 -2;18717 -2;18764 -2;19208 -1;19242 -1;19737 -1;19779 -1;19896 -1;19916 -1;19941 -1;19966 -1;20219 -2;20258 -2;20479 -2;20527 -2;20665 -1;20684 -1;20716 -1;20753 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04105 P005.1751;16775 P005.1752;16818 P005.1699;17113 P005.1727;17175 P005.1700;18284 P005.1741;18323 P005.1701;18717 P005.1728;18764 P005.1702;18284 P005.1761;18323 P005.1703;18717 P005.1759;18764 P005.1704;19208 P005.1742;19242 P005.1705;19737 P005.1730;19779 P005.1706;19896 P005.1762;19916 P005.1715;19941 P005.1760;19966 P005.1716;20219 P005.1745;20258 P005.1717;20479 P005.1736;20527 P005.1718;20219 P005.1750;20258 P005.1719;20479 P005.1737;20527 P005.1720;20665 P005.1746;20684 P005.1721;20716 P005.1738;20753 P005.1722"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.DegreeTransfer.Extensions.x4_126_4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (1405803) 33554432, degreeTerms% "04104 1;04105 -1;16775 -1;16818 -1;17113 -1;17175 -1;18284 -2;18323 -2;18717 -2;18764 -2;19208 -1;19242 -1;19737 -1;19779 -1;19896 -1;19916 -1;19941 -1;19966 -1;20219 -2;20258 -2;20479 -2;20527 -2;20665 -1;20684 -1;20716 -1;20753 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows02544
end
