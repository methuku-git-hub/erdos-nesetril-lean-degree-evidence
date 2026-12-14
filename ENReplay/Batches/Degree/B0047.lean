module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126
public import ENReplay.DegreeTransfer.Extensions
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P006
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
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows03008

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00674 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-521261) 67108864, degreeTerms% "00674 1;00676 -1;01618 -1;01831 -1;02976 -1;03441 -2;02921 -1;03599 -1;03758 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00676 P003.1004;01618 P002.0776;01831 P002.0769;02921 P002.0817;03441 P002.0771;02976 P002.0820;03441 P002.0831;03599 P002.0813;03758 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00674 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1092343) 33554432, degreeTerms% "00674 1;00675 -1;02141 -1;02921 -1;02976 -1;03441 -1;03169 -1;03599 -2;03758 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00675 P003.1004;02141 P002.0780;02921 P002.0817;02976 P002.0821;03441 P002.0771;03169 P002.0781;03599 P002.0813;03599 P002.0832;03758 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[1, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00674 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1092343) 33554432, degreeTerms% "00674 1;00675 -1;02141 -1;02976 -1;02921 -1;03441 -1;03169 -1;03599 -2;03758 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00675 P003.1004;02141 P002.0780;02921 P002.0817;02976 P002.0821;03441 P002.0771;03169 P002.0781;03599 P002.0813;03599 P002.0832;03758 P002.0775"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01609 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1226485) 67108864, degreeTerms% "01609 1;01613 -1;04300 -1;04423 -1;06527 -1;06927 -1;06499 -1;06901 -1;09256 -1;09437 -1;07699 -1;08013 -1;10598 -1;10862 -1;10514 -1;10823 -1;11574 -1;11729 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01613 P002.0776;04300 P002.0798;04423 P002.0783;06499 P002.0799;06901 P002.0785;06527 P002.0800;06927 P002.0787;09256 P002.0801;09437 P002.0789;07699 P002.0802;08013 P002.0791;10514 P002.0803;10823 P002.0793;10598 P002.0804;10862 P002.0826;11574 P002.0805;11729 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01609 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-466579) 33554432, degreeTerms% "01609 1;01618 -1;04178 -1;04423 -1;05763 -1;06927 -1;05737 -1;06901 -1;08510 -1;09437 -1;07377 -1;08013 -1;10168 -1;10862 -1;10136 -1;10823 -1;11392 -1;11729 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01618 P002.0776;04178 P002.0782;04423 P002.0783;05737 P002.0823;06901 P002.0785;05763 P002.0824;06927 P002.0787;08510 P002.0815;09437 P002.0789;07377 P002.0790;08013 P002.0791;10136 P002.0792;10823 P002.0793;10168 P002.0825;10862 P002.0826;11392 P002.0796;11729 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01609 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1149557) 33554432, degreeTerms% "01609 1;01611 -1;05322 -1;06527 -1;05763 -1;06927 -1;08381 -1;09256 -1;08510 -1;09437 -1;09958 -1;10598 -1;10168 -1;10862 -1;11167 -1;11574 -1;11392 -1;11729 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01611 P002.0776;05322 P002.0816;05763 P002.0824;06527 P002.0800;06927 P002.0787;08381 P002.0808;08510 P002.0815;09256 P002.0801;09437 P002.0789;09958 P002.0812;10168 P002.0825;10598 P002.0804;10862 P002.0826;11167 P002.0810;11392 P002.0796;11574 P002.0805;11729 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01609 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-204643) 16777216, degreeTerms% "01609 1;01612 -1;05259 -1;06499 -1;05737 -1;06901 -1;08381 -1;09256 -1;08510 -1;09437 -1;09888 -1;10514 -1;10136 -1;10823 -1;11167 -1;11574 -1;11392 -1;11729 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01612 P002.0776;05259 P002.0807;05737 P002.0823;06499 P002.0799;06901 P002.0785;08381 P002.0808;08510 P002.0815;09256 P002.0801;09437 P002.0789;09888 P002.0809;10136 P002.0792;10514 P002.0803;10823 P002.0793;11167 P002.0810;11392 P002.0796;11574 P002.0805;11729 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01609 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-832177) 33554432, degreeTerms% "01609 1;01610 -1;07180 -1;07699 -1;07377 -1;08013 -1;09958 -1;10598 -1;10168 -1;10862 -1;09888 -1;10514 -1;10136 -1;10823 -1;11167 -1;11574 -1;11392 -1;11729 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01610 P002.0776;07180 P002.0811;07377 P002.0790;07699 P002.0802;08013 P002.0791;09888 P002.0809;10136 P002.0792;10514 P002.0803;10823 P002.0793;09958 P002.0812;10168 P002.0825;10598 P002.0804;10862 P002.0826;11167 P002.0810;11392 P002.0796;11574 P002.0805;11729 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04297 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (328937) 33554432, degreeTerms% "04297 1;04300 -1;16055 -1;16104 -1;16983 -1;17265 -2;16995 -1;18903 -1;19371 -1;17153 -1;17373 -2;19167 -1;19687 -2;19172 -1;19693 -2;20869 -1;21009 -2;17307 -1;19572 -1;19566 -1;20966 -1;20191 -1;20458 -1;21146 -1;21269 -2;21152 -1;21342 -1;21382 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04300 P006.1973;16055 P006.1941;16104 P006.1942;16983 P006.1943;17265 P006.1944;16995 P006.1945;17265 P006.2014;18903 P006.1947;19371 P006.1948;17153 P006.1949;17373 P006.1950;19167 P006.1951;19687 P006.1952;19172 P006.1953;19693 P006.1954;20869 P006.1955;21009 P006.1956;17307 P006.2015;17373 P006.2016;19572 P006.1959;19693 P006.1960;19566 P006.1961;19687 P006.1962;20966 P006.2017;21009 P006.2018;20191 P006.1965;20458 P006.1966;21146 P006.1967;21269 P006.1968;21152 P006.2009;21269 P006.2019;21342 P006.1971;21382 P006.1972"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04297 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (328937) 33554432, degreeTerms% "04297 1;04300 -1;16055 -1;16104 -1;16995 -1;17265 -2;16983 -1;18903 -1;19371 -1;17307 -1;17373 -2;19566 -1;19687 -2;19572 -1;19693 -2;20966 -1;21009 -2;17153 -1;19172 -1;19167 -1;20869 -1;20191 -1;20458 -1;21152 -1;21269 -2;21146 -1;21342 -1;21382 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04300 P006.1973;16055 P006.1941;16104 P006.1942;16983 P006.1943;17265 P006.1944;16995 P006.1945;17265 P006.2014;18903 P006.1947;19371 P006.1948;17153 P006.1949;17373 P006.1950;19167 P006.1951;19687 P006.1952;19172 P006.1953;19693 P006.1954;20869 P006.1955;21009 P006.1956;17307 P006.2015;17373 P006.2016;19572 P006.1959;19693 P006.1960;19566 P006.1961;19687 P006.1962;20966 P006.2017;21009 P006.2018;20191 P006.1965;20458 P006.1966;21146 P006.1967;21269 P006.1968;21152 P006.2009;21269 P006.2019;21342 P006.1971;21382 P006.1972"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04297 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-20917) 4194304, degreeTerms% "04297 1;04299 -1;16884 -1;16983 -1;16995 -1;17265 -1;18850 -1;18903 -2;19371 -1;19067 -1;19167 -1;19566 -1;19687 -1;20834 -2;20869 -2;20966 -2;21009 -2;19072 -1;19572 -1;19172 -1;19693 -1;21111 -1;21146 -1;21152 -1;21269 -1;21296 -1;21342 -2;21382 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04299 P006.1973;16884 P006.1974;16983 P006.1943;16995 P006.1975;17265 P006.1944;18850 P006.1976;18903 P006.1947;18903 P006.2020;19371 P006.1948;19067 P006.1978;19167 P006.1951;19566 P006.1979;19687 P006.1952;20834 P006.1980;20869 P006.1955;20966 P006.1981;21009 P006.1956;19072 P006.1982;19572 P006.1959;19172 P006.1983;19693 P006.1960;20834 P006.2021;20966 P006.2017;20869 P006.2022;21009 P006.2018;21111 P006.1986;21146 P006.1967;21152 P006.2023;21269 P006.1968;21296 P006.1988;21342 P006.1971;21342 P006.2024;21382 P006.1972"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04297 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-20917) 4194304, degreeTerms% "04297 1;04299 -1;16884 -1;16995 -1;16983 -1;17265 -1;18850 -1;18903 -2;19371 -1;19072 -1;19172 -1;19572 -1;19693 -1;20834 -2;20869 -2;20966 -2;21009 -2;19067 -1;19566 -1;19167 -1;19687 -1;21111 -1;21152 -1;21146 -1;21269 -1;21296 -1;21342 -2;21382 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04299 P006.1973;16884 P006.1974;16983 P006.1943;16995 P006.1975;17265 P006.1944;18850 P006.1976;18903 P006.1947;18903 P006.2020;19371 P006.1948;19067 P006.1978;19167 P006.1951;19566 P006.1979;19687 P006.1952;20834 P006.1980;20869 P006.1955;20966 P006.1981;21009 P006.1956;19072 P006.1982;19572 P006.1959;19172 P006.1983;19693 P006.1960;20834 P006.2021;20966 P006.2017;20869 P006.2022;21009 P006.2018;21111 P006.1986;21146 P006.1967;21152 P006.2023;21269 P006.1968;21296 P006.1988;21342 P006.1971;21342 P006.2024;21382 P006.1972"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04297 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (22697) 33554432, degreeTerms% "04297 1;04298 -1;17043 -1;17153 -1;17307 -1;17373 -1;19067 -1;19167 -1;19566 -1;19687 -1;19072 -1;19172 -1;19572 -1;19693 -1;20834 -1;20869 -1;20966 -1;21009 -1;20130 -1;20191 -2;20458 -1;21111 -2;21146 -2;21152 -2;21269 -2;21296 -1;21342 -2;21382 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04298 P006.1973;17043 P006.1990;17153 P006.1949;17307 P006.1991;17373 P006.1950;19067 P006.1978;19167 P006.1951;19566 P006.1979;19687 P006.1952;19072 P006.1992;19172 P006.1953;19572 P006.1993;19693 P006.1954;20834 P006.1980;20869 P006.1955;20966 P006.1981;21009 P006.1956;20130 P006.1994;20191 P006.1965;20191 P006.2025;20458 P006.1966;21111 P006.1986;21146 P006.1967;21152 P006.2023;21269 P006.1968;21111 P006.2026;21152 P006.2009;21146 P006.1997;21269 P006.2019;21296 P006.1988;21342 P006.1971;21342 P006.2024;21382 P006.1972"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04297 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (22697) 33554432, degreeTerms% "04297 1;04298 -1;17043 -1;17307 -1;17153 -1;17373 -1;19072 -1;19572 -1;19172 -1;19693 -1;19067 -1;19566 -1;19167 -1;19687 -1;20834 -1;20966 -1;20869 -1;21009 -1;20130 -1;20191 -2;20458 -1;21111 -2;21146 -2;21152 -2;21269 -2;21296 -1;21342 -2;21382 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04298 P006.1973;17043 P006.1990;17153 P006.1949;17307 P006.1991;17373 P006.1950;19067 P006.1978;19167 P006.1951;19566 P006.1979;19687 P006.1952;19072 P006.1992;19172 P006.1953;19572 P006.1993;19693 P006.1954;20834 P006.1980;20869 P006.1955;20966 P006.1981;21009 P006.1956;20130 P006.1994;20191 P006.1965;20191 P006.2025;20458 P006.1966;21111 P006.1986;21146 P006.1967;21152 P006.2023;21269 P006.1968;21111 P006.2026;21152 P006.2009;21146 P006.1997;21269 P006.2019;21296 P006.1988;21342 P006.1971;21342 P006.2024;21382 P006.1972"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01646 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-654367) 33554432, degreeTerms% "01646 1;01650 -1;04307 -1;04434 -1;06562 -1;06952 -1;06576 -1;06958 -1;09289 -1;09454 -1;07670 -1;07973 -1;10556 -1;10849 -1;10563 -1;10856 -1;11592 -1;11747 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01650 P002.0776;04307 P002.0818;04434 P002.0783;06562 P002.0799;06952 P002.0785;06576 P002.0800;06958 P002.0787;09289 P002.0801;09454 P002.0789;07670 P002.0802;07973 P002.0791;10556 P002.0803;10849 P002.0793;10563 P002.0804;10856 P002.0795;11592 P002.0805;11747 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01646 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (450571) 16777216, degreeTerms% "01646 1;01655 -1;04196 -1;04434 -1;05788 -1;06952 -1;05795 -1;06958 -1;08521 -1;09454 -1;07348 -1;07973 -1;10155 -1;10849 -1;10162 -1;10856 -1;11418 -1;11747 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01655 P002.0776;04196 P002.0782;04434 P002.0783;05788 P002.0823;06952 P002.0785;05795 P002.0786;06958 P002.0787;08521 P002.0815;09454 P002.0789;07348 P002.0790;07973 P002.0791;10155 P002.0792;10849 P002.0793;10162 P002.0794;10856 P002.0795;11418 P002.0796;11747 P002.0797"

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

end EN.Certificate.ReplayDegreeRows.Rows03008
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03024

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01646 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2157287) 67108864, degreeTerms% "01646 1;01649 -1;05350 -1;06562 -1;05788 -1;06952 -1;08427 -1;09289 -1;08521 -1;09454 -1;09923 -1;10556 -1;10155 -1;10849 -1;11193 -1;11592 -1;11418 -1;11747 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01649 P002.0776;05350 P002.0807;05788 P002.0823;06562 P002.0799;06952 P002.0785;08427 P002.0808;08521 P002.0815;09289 P002.0801;09454 P002.0789;09923 P002.0809;10155 P002.0792;10556 P002.0803;10849 P002.0793;11193 P002.0810;11418 P002.0796;11592 P002.0805;11747 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01646 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1256343) 67108864, degreeTerms% "01646 1;01648 -1;05364 -1;06576 -1;05795 -1;06958 -1;08427 -1;09289 -1;08521 -1;09454 -1;09930 -1;10563 -1;10162 -1;10856 -1;11193 -1;11592 -1;11418 -1;11747 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01648 P002.0776;05364 P002.0816;05795 P002.0786;06576 P002.0800;06958 P002.0787;08427 P002.0808;08521 P002.0815;09289 P002.0801;09454 P002.0789;09930 P002.0812;10162 P002.0794;10563 P002.0804;10856 P002.0795;11193 P002.0810;11418 P002.0796;11592 P002.0805;11747 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01646 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (48719) 16777216, degreeTerms% "01646 1;01647 -1;07147 -1;07670 -1;07348 -1;07973 -1;09923 -1;10556 -1;10155 -1;10849 -1;09930 -1;10563 -1;10162 -1;10856 -1;11193 -1;11592 -1;11418 -1;11747 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01647 P002.0776;07147 P002.0811;07348 P002.0790;07670 P002.0802;07973 P002.0791;09923 P002.0809;10155 P002.0792;10556 P002.0803;10849 P002.0793;09930 P002.0812;10162 P002.0794;10563 P002.0804;10856 P002.0795;11193 P002.0810;11418 P002.0796;11592 P002.0805;11747 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04301 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (1179413) 67108864, degreeTerms% "04301 1;04307 -1;16056 -1;16105 -1;16984 -1;17266 -1;16997 -1;17271 -1;18904 -1;19372 -1;17151 -1;17371 -1;19166 -1;19686 -1;19173 -1;19694 -1;20870 -1;21010 -1;17311 -1;17378 -1;19579 -1;19700 -1;19581 -1;19702 -1;20973 -1;21013 -1;20189 -1;20452 -1;21145 -1;21268 -1;21153 -1;21273 -1;21343 -1;21383 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04307 P006.1998;16056 P006.1941;16105 P006.1942;16984 P006.1943;17266 P006.1944;16997 P006.1945;17271 P006.1946;18904 P006.1947;19372 P006.1948;17151 P006.1949;17371 P006.1950;19166 P006.1951;19686 P006.1952;19173 P006.1953;19694 P006.1954;20870 P006.1955;21010 P006.1956;17311 P006.1957;17378 P006.1958;19579 P006.1959;19700 P006.1960;19581 P006.1961;19702 P006.1962;20973 P006.1963;21013 P006.1964;20189 P006.1965;20452 P006.2027;21145 P006.1967;21268 P006.1968;21153 P006.2009;21273 P006.2019;21343 P006.1971;21383 P006.1972"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04301 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (223157) 67108864, degreeTerms% "04301 1;04306 -1;16059 -1;16105 -1;17000 -1;17266 -1;17001 -1;17271 -1;18908 -1;19372 -1;17305 -1;17371 -1;19565 -1;19686 -1;19573 -1;19694 -1;20967 -1;21010 -1;17157 -1;17378 -1;19178 -1;19700 -1;19180 -1;19702 -1;20872 -1;21013 -1;20184 -1;20452 -1;21149 -1;21268 -1;21151 -1;21273 -1;21345 -1;21383 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04306 P006.1998;16059 P006.1999;16105 P006.1942;17000 P006.1975;17266 P006.1944;17001 P006.2000;17271 P006.1946;18908 P006.1977;19372 P006.1948;17305 P006.1991;17371 P006.1950;19565 P006.1979;19686 P006.1952;19573 P006.1993;19694 P006.1954;20967 P006.1981;21010 P006.1956;17157 P006.2001;17378 P006.1958;19178 P006.1983;19700 P006.1960;19180 P006.2002;19702 P006.1962;20872 P006.1985;21013 P006.1964;20184 P006.1995;20452 P006.2027;21149 P006.1987;21268 P006.1968;21151 P006.1997;21273 P006.2019;21345 P006.1989;21383 P006.1972"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.DegreeTransfer.Extensions.x4_247_1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04301 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-9257) 1048576, degreeTerms% "04301 1;04305 -1;16885 -1;16984 -1;17000 -1;17266 -1;18851 -1;18904 -1;18908 -1;19372 -1;19066 -1;19166 -1;19565 -1;19686 -1;20835 -1;20870 -1;20967 -1;21010 -1;19078 -1;19579 -1;19178 -1;19700 -1;20840 -1;20973 -1;20872 -1;21013 -1;21110 -1;21145 -1;21149 -1;21268 -1;21297 -1;21343 -1;21345 -1;21383 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04305 P006.1998;16885 P006.1974;16984 P006.1943;17000 P006.1975;17266 P006.1944;18851 P006.1976;18904 P006.1947;18908 P006.1977;19372 P006.1948;19066 P006.1978;19166 P006.1951;19565 P006.1979;19686 P006.1952;20835 P006.1980;20870 P006.1955;20967 P006.1981;21010 P006.1956;19078 P006.1982;19579 P006.1959;19178 P006.1983;19700 P006.1960;20840 P006.1984;20973 P006.1963;20872 P006.1985;21013 P006.1964;21110 P006.1986;21145 P006.1967;21149 P006.1987;21268 P006.1968;21297 P006.1988;21343 P006.1971;21345 P006.1989;21383 P006.1972"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04301 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-139899) 8388608, degreeTerms% "04301 1;04304 -1;16890 -1;16997 -1;17001 -1;17271 -1;18851 -1;18904 -1;18908 -1;19372 -1;19073 -1;19173 -1;19573 -1;19694 -1;20835 -1;20870 -1;20967 -1;21010 -1;19080 -1;19581 -1;19180 -1;19702 -1;20840 -1;20973 -1;20872 -1;21013 -1;21118 -1;21153 -1;21151 -1;21273 -1;21297 -1;21343 -1;21345 -1;21383 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04304 P006.1998;16890 P006.2003;16997 P006.1945;17001 P006.2000;17271 P006.1946;18851 P006.1976;18904 P006.1947;18908 P006.1977;19372 P006.1948;19073 P006.1992;19173 P006.1953;19573 P006.1993;19694 P006.1954;20835 P006.1980;20870 P006.1955;20967 P006.1981;21010 P006.1956;19080 P006.2004;19581 P006.1961;19180 P006.2002;19702 P006.1962;20840 P006.1984;20973 P006.1963;20872 P006.1985;21013 P006.1964;21118 P006.2026;21153 P006.2009;21151 P006.1997;21273 P006.2019;21297 P006.1988;21343 P006.1971;21345 P006.1989;21383 P006.1972"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.DegreeTransfer.Extensions.x4_247_3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04301 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (2309947) 67108864, degreeTerms% "04301 1;04303 -1;17041 -1;17151 -1;17305 -1;17371 -1;19066 -1;19166 -1;19565 -1;19686 -1;19073 -1;19173 -1;19573 -1;19694 -1;20835 -1;20870 -1;20967 -1;21010 -1;20124 -1;20189 -1;20184 -1;20452 -1;21110 -1;21145 -1;21149 -1;21268 -1;21118 -1;21153 -1;21151 -1;21273 -1;21297 -1;21343 -1;21345 -1;21383 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04303 P006.1998;17041 P006.1990;17151 P006.1949;17305 P006.1991;17371 P006.1950;19066 P006.1978;19166 P006.1951;19565 P006.1979;19686 P006.1952;19073 P006.1992;19173 P006.1953;19573 P006.1993;19694 P006.1954;20835 P006.1980;20870 P006.1955;20967 P006.1981;21010 P006.1956;20124 P006.2028;20189 P006.1965;20184 P006.1995;20452 P006.2027;21110 P006.1986;21145 P006.1967;21149 P006.1987;21268 P006.1968;21118 P006.2026;21153 P006.2009;21151 P006.1997;21273 P006.2019;21297 P006.1988;21343 P006.1971;21345 P006.1989;21383 P006.1972"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04301 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (933447) 33554432, degreeTerms% "04301 1;04302 -1;17047 -1;17311 -1;17157 -1;17378 -1;19078 -1;19579 -1;19178 -1;19700 -1;19080 -1;19581 -1;19180 -1;19702 -1;20840 -1;20973 -1;20872 -1;21013 -1;20124 -1;20189 -1;20184 -1;20452 -1;21110 -1;21145 -1;21149 -1;21268 -1;21118 -1;21153 -1;21151 -1;21273 -1;21297 -1;21343 -1;21345 -1;21383 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04302 P006.1998;17047 P006.2005;17311 P006.1957;17157 P006.2001;17378 P006.1958;19078 P006.1982;19579 P006.1959;19178 P006.1983;19700 P006.1960;19080 P006.2004;19581 P006.1961;19180 P006.2002;19702 P006.1962;20840 P006.1984;20973 P006.1963;20872 P006.1985;21013 P006.1964;20124 P006.2028;20189 P006.1965;20184 P006.1995;20452 P006.2027;21110 P006.1986;21145 P006.1967;21149 P006.1987;21268 P006.1968;21118 P006.2026;21153 P006.2009;21151 P006.1997;21273 P006.2019;21297 P006.1988;21343 P006.1971;21345 P006.1989;21383 P006.1972"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.DegreeTransfer.Extensions.x4_247_5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01627 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (10121) 67108864, degreeTerms% "01627 1;01634 -1;04184 -1;04428 -1;05783 -2;06945 -2;08516 -1;09442 -1;07329 -1;07953 -1;10143 -2;10830 -2;11398 -1;11735 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01634 P002.0776;04184 P002.0782;04428 P002.0783;05783 P002.0823;06945 P002.0785;05783 P002.0824;06945 P002.0787;08516 P006.2007;09442 P006.2008;07329 P002.0790;07953 P002.0791;10143 P002.0792;10830 P002.0793;10143 P002.0794;10830 P002.0795;11398 P002.0796;11735 P002.0797"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01627 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2794307) 67108864, degreeTerms% "01627 1;01630 -1;04312 -1;04428 -1;06555 -2;06945 -2;09276 -1;09442 -1;07652 -1;07953 -1;10535 -2;10830 -2;11580 -1;11735 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01630 P002.0776;04312 P002.0798;04428 P002.0783;06555 P002.0799;06945 P002.0785;06555 P002.0800;06945 P002.0787;09276 P002.0801;09442 P006.2008;07652 P002.0802;07953 P002.0791;10535 P002.0803;10830 P002.0793;10535 P002.0804;10830 P002.0795;11580 P002.0805;11735 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01627 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (4441) 4194304, degreeTerms% "01627 1;01629 -1;05343 -1;05783 -1;06555 -1;06945 -1;08421 -1;08516 -1;09276 -1;09442 -1;09909 -1;10143 -1;10535 -1;10830 -1;11173 -1;11398 -1;11580 -1;11735 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01629 P002.0806;05343 P002.0807;05783 P002.0823;06555 P002.0799;06945 P002.0785;08421 P002.0808;08516 P006.2007;09276 P002.0801;09442 P006.2008;09909 P002.0809;10143 P002.0792;10535 P002.0803;10830 P002.0793;11173 P002.0810;11398 P002.0796;11580 P002.0805;11735 P002.0797"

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

noncomputable def row12 : WeightedRow := ⟨mkRat (4441) 4194304, degreeTerms% "01627 1;01629 -1;05343 -1;05783 -1;06555 -1;06945 -1;08421 -1;08516 -1;09276 -1;09442 -1;09909 -1;10143 -1;10535 -1;10830 -1;11173 -1;11398 -1;11580 -1;11735 -1"⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01627 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-425159) 33554432, degreeTerms% "01627 1;01628 -1;07133 -1;07329 -1;07652 -1;07953 -1;09909 -2;10143 -2;10535 -2;10830 -2;11173 -1;11398 -1;11580 -1;11735 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01628 P002.0776;07133 P002.0811;07329 P002.0790;07652 P002.0802;07953 P002.0791;09909 P002.0809;10143 P002.0792;10535 P002.0803;10830 P002.0793;09909 P002.0812;10143 P002.0794;10535 P002.0804;10830 P002.0795;11173 P002.0810;11398 P002.0796;11580 P002.0805;11735 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04308 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-546763) 67108864, degreeTerms% "04308 1;04313 -1;16057 -1;16106 -1;16999 -2;17273 -2;18907 -1;19375 -1;17155 -1;17375 -1;19177 -2;19698 -2;20871 -1;21011 -1;17313 -1;17384 -1;19595 -2;19716 -2;20988 -1;21024 -1;20181 -1;20449 -1;21147 -2;21270 -2;21344 -1;21384 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04313 P006.1998;16057 P006.1941;16106 P006.1942;16999 P006.1943;17273 P006.1944;16999 P006.1945;17273 P006.1946;18907 P006.1947;19375 P006.1948;17155 P006.1949;17375 P006.1950;19177 P006.1951;19698 P006.1952;19177 P006.1953;19698 P006.1954;20871 P006.1955;21011 P006.1956;17313 P006.1957;17384 P006.1958;19595 P006.1959;19716 P006.1960;19595 P006.1961;19716 P006.1962;20988 P006.1963;21024 P006.1964;20181 P006.1965;20449 P006.1966;21147 P006.1967;21270 P006.1968;21147 P006.1969;21270 P006.1970;21344 P006.1971;21384 P006.1972"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04308 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-48791) 33554432, degreeTerms% "04308 1;04312 -1;16064 -1;16106 -1;17011 -2;17273 -2;18916 -1;19375 -1;17309 -1;17375 -1;19577 -2;19698 -2;20971 -1;21011 -1;17159 -1;17384 -1;19188 -2;19716 -2;20880 -1;21024 -1;20194 -1;20449 -1;21161 -2;21270 -2;21350 -1;21384 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04312 P006.1998;16064 P006.1999;16106 P006.1942;17011 P006.1975;17273 P006.1944;17011 P006.2000;17273 P006.1946;18916 P006.1977;19375 P006.1948;17309 P006.1991;17375 P006.1950;19577 P006.1979;19698 P006.1952;19577 P006.1993;19698 P006.1954;20971 P006.1981;21011 P006.1956;17159 P006.2001;17384 P006.1958;19188 P006.1983;19716 P006.1960;19188 P006.2002;19716 P006.1962;20880 P006.1985;21024 P006.1964;20194 P006.1995;20449 P006.1966;21161 P006.1987;21270 P006.1968;21161 P006.1997;21270 P006.1970;21350 P006.1989;21384 P006.1972"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.DegreeTransfer.Extensions.x4_247_1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03024
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03040

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04308 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (132103) 16777216, degreeTerms% "04308 1;04311 -1;16892 -1;16999 -1;17011 -1;17273 -1;18854 -1;18907 -1;18916 -1;19375 -1;19077 -1;19177 -1;19577 -1;19698 -1;20839 -1;20871 -1;20971 -1;21011 -1;19088 -1;19595 -1;19188 -1;19716 -1;20850 -1;20988 -1;20880 -1;21024 -1;21115 -1;21147 -1;21161 -1;21270 -1;21298 -1;21344 -1;21350 -1;21384 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04311 P006.2006;16892 P006.1974;16999 P006.1943;17011 P006.1975;17273 P006.1944;18854 P006.1976;18907 P006.1947;18916 P006.1977;19375 P006.1948;19077 P006.1978;19177 P006.1951;19577 P006.1979;19698 P006.1952;20839 P006.1980;20871 P006.1955;20971 P006.1981;21011 P006.1956;19088 P006.1982;19595 P006.1959;19188 P006.1983;19716 P006.1960;20850 P006.1984;20988 P006.1963;20880 P006.1985;21024 P006.1964;21115 P006.1986;21147 P006.1967;21161 P006.1987;21270 P006.1968;21298 P006.1988;21344 P006.1971;21350 P006.1989;21384 P006.1972"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (132103) 16777216, degreeTerms% "04308 1;04311 -1;16892 -1;16999 -1;17011 -1;17273 -1;18854 -1;18907 -1;18916 -1;19375 -1;19077 -1;19177 -1;19577 -1;19698 -1;20839 -1;20871 -1;20971 -1;21011 -1;19088 -1;19595 -1;19188 -1;19716 -1;20850 -1;20988 -1;20880 -1;21024 -1;21115 -1;21147 -1;21161 -1;21270 -1;21298 -1;21344 -1;21350 -1;21384 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04308 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-433809) 33554432, degreeTerms% "04308 1;04310 -1;17045 -1;17155 -1;17309 -1;17375 -1;19077 -2;19177 -2;19577 -2;19698 -2;20839 -1;20871 -1;20971 -1;21011 -1;20121 -1;20181 -1;20194 -1;20449 -1;21115 -2;21147 -2;21161 -2;21270 -2;21298 -1;21344 -1;21350 -1;21384 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04310 P006.1998;17045 P006.1990;17155 P006.1949;17309 P006.1991;17375 P006.1950;19077 P006.1978;19177 P006.1951;19577 P006.1979;19698 P006.1952;19077 P006.1992;19177 P006.1953;19577 P006.1993;19698 P006.1954;20839 P006.1980;20871 P006.1955;20971 P006.1981;21011 P006.1956;20121 P006.1994;20181 P006.1965;20194 P006.1995;20449 P006.1966;21115 P006.1986;21147 P006.1967;21161 P006.1987;21270 P006.1968;21115 P006.1996;21147 P006.1969;21161 P006.1997;21270 P006.1970;21298 P006.1988;21344 P006.1971;21350 P006.1989;21384 P006.1972"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04308 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-457391) 33554432, degreeTerms% "04308 1;04309 -1;17049 -1;17313 -1;17159 -1;17384 -1;19088 -2;19595 -2;19188 -2;19716 -2;20850 -1;20988 -1;20880 -1;21024 -1;20121 -1;20181 -1;20194 -1;20449 -1;21115 -2;21147 -2;21161 -2;21270 -2;21298 -1;21344 -1;21350 -1;21384 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04309 P006.1998;17049 P006.2005;17313 P006.1957;17159 P006.2001;17384 P006.1958;19088 P006.1982;19595 P006.1959;19188 P006.1983;19716 P006.1960;19088 P006.2004;19595 P006.1961;19188 P006.2002;19716 P006.1962;20850 P006.1984;20988 P006.1963;20880 P006.1985;21024 P006.1964;20121 P006.1994;20181 P006.1965;20194 P006.1995;20449 P006.1966;21115 P006.1986;21147 P006.1967;21161 P006.1987;21270 P006.1968;21115 P006.1996;21147 P006.1969;21161 P006.1997;21270 P006.1970;21298 P006.1988;21344 P006.1971;21350 P006.1989;21384 P006.1972"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.DegreeTransfer.Extensions.x4_247_5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04314 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-894571) 67108864, degreeTerms% "04314 1;04317 -1;16060 -1;16107 -1;17002 -2;17274 -2;18909 -1;19376 -1;17156 -1;17377 -2;19179 -2;19701 -4;20873 -1;21014 -2;17310 -1;19580 -2;20974 -1;20183 -1;20451 -1;21150 -2;21272 -2;21346 -1;21385 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04317 P006.1940;16060 P006.1941;16107 P006.1942;17002 P006.1943;17274 P006.1944;17002 P006.1945;17274 P006.1946;18909 P006.1947;19376 P006.1948;17156 P006.1949;17377 P006.1950;19179 P006.1951;19701 P006.1952;19179 P006.1953;19701 P006.1954;20873 P006.1955;21014 P006.1956;17310 P006.1957;17377 P006.1958;19580 P006.1959;19701 P006.1960;19580 P006.1961;19701 P006.1962;20974 P006.1963;21014 P006.1964;20183 P006.1965;20451 P006.1966;21150 P006.1967;21272 P006.1968;21150 P006.1969;21272 P006.1970;21346 P006.1971;21385 P006.1972"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04314 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-894571) 67108864, degreeTerms% "04314 1;04317 -1;16060 -1;16107 -1;17002 -2;17274 -2;18909 -1;19376 -1;17310 -1;17377 -2;19580 -2;19701 -4;20974 -1;21014 -2;17156 -1;19179 -2;20873 -1;20183 -1;20451 -1;21150 -2;21272 -2;21346 -1;21385 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04317 P006.1940;16060 P006.1941;16107 P006.1942;17002 P006.1943;17274 P006.1944;17002 P006.1945;17274 P006.1946;18909 P006.1947;19376 P006.1948;17156 P006.1949;17377 P006.1950;19179 P006.1951;19701 P006.1952;19179 P006.1953;19701 P006.1954;20873 P006.1955;21014 P006.1956;17310 P006.1957;17377 P006.1958;19580 P006.1959;19701 P006.1960;19580 P006.1961;19701 P006.1962;20974 P006.1963;21014 P006.1964;20183 P006.1965;20451 P006.1966;21150 P006.1967;21272 P006.1968;21150 P006.1969;21272 P006.1970;21346 P006.1971;21385 P006.1972"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.DegreeTransfer.Extensions.x4_247_0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04314 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2238035) 33554432, degreeTerms% "04314 1;04316 -1;16893 -1;17002 -2;17274 -1;18855 -1;18909 -2;19376 -1;19079 -2;19179 -2;19580 -2;19701 -2;20841 -2;20873 -2;20974 -2;21014 -2;21117 -1;21150 -2;21272 -1;21299 -1;21346 -2;21385 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04316 P006.1973;16893 P006.1974;17002 P006.1943;17002 P006.1975;17274 P006.1944;18855 P006.1976;18909 P006.1947;18909 P006.1977;19376 P006.1948;19079 P006.1978;19179 P006.1951;19580 P006.1979;19701 P006.1952;20841 P006.1980;20873 P006.1955;20974 P006.1981;21014 P006.1956;19079 P006.1982;19580 P006.1959;19179 P006.1983;19701 P006.1960;20841 P006.1984;20974 P006.1963;20873 P006.1985;21014 P006.1964;21117 P006.1986;21150 P006.1967;21150 P006.1987;21272 P006.1968;21299 P006.1988;21346 P006.1971;21346 P006.1989;21385 P006.1972"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.DegreeTransfer.Extensions.x4_247_2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2238035) 33554432, degreeTerms% "04314 1;04316 -1;16893 -1;17002 -2;17274 -1;18855 -1;18909 -2;19376 -1;19079 -2;19179 -2;19580 -2;19701 -2;20841 -2;20873 -2;20974 -2;21014 -2;21117 -1;21150 -2;21272 -1;21299 -1;21346 -2;21385 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04314 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (545953) 33554432, degreeTerms% "04314 1;04315 -1;17046 -1;17156 -1;17310 -1;17377 -1;19079 -2;19179 -2;19580 -2;19701 -2;20841 -1;20873 -1;20974 -1;21014 -1;20123 -1;20183 -2;20451 -1;21117 -2;21150 -4;21272 -2;21299 -1;21346 -2;21385 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04315 P006.1940;17046 P006.1990;17156 P006.1949;17310 P006.1991;17377 P006.1950;19079 P006.1978;19179 P006.1951;19580 P006.1979;19701 P006.1952;19079 P006.1992;19179 P006.1953;19580 P006.1993;19701 P006.1954;20841 P006.1980;20873 P006.1955;20974 P006.1981;21014 P006.1956;20123 P006.1994;20183 P006.1965;20183 P006.1995;20451 P006.1966;21117 P006.1986;21150 P006.1967;21150 P006.1987;21272 P006.1968;21117 P006.1996;21150 P006.1969;21150 P006.1997;21272 P006.1970;21299 P006.1988;21346 P006.1971;21346 P006.1989;21385 P006.1972"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨247, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04314 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (545953) 33554432, degreeTerms% "04314 1;04315 -1;17046 -1;17310 -1;17156 -1;17377 -1;19079 -2;19580 -2;19179 -2;19701 -2;20841 -1;20974 -1;20873 -1;21014 -1;20123 -1;20183 -2;20451 -1;21117 -2;21150 -4;21272 -2;21299 -1;21346 -2;21385 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04315 P006.1940;17046 P006.1990;17156 P006.1949;17310 P006.1991;17377 P006.1950;19079 P006.1978;19179 P006.1951;19580 P006.1979;19701 P006.1952;19079 P006.1992;19179 P006.1953;19580 P006.1993;19701 P006.1954;20841 P006.1980;20873 P006.1955;20974 P006.1981;21014 P006.1956;20123 P006.1994;20183 P006.1965;20183 P006.1995;20451 P006.1966;21117 P006.1986;21150 P006.1967;21150 P006.1987;21272 P006.1968;21117 P006.1996;21150 P006.1969;21150 P006.1997;21272 P006.1970;21299 P006.1988;21346 P006.1971;21346 P006.1989;21385 P006.1972"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.DegreeTransfer.Extensions.x4_247_4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01705 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1615055) 33554432, degreeTerms% "01705 1;01709 -1;04323 -1;04452 -1;07716 -1;08072 -1;07787 -2;08112 -2;11121 -2;11531 -2;11175 -1;11582 -1;11792 -1;11886 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01709 P002.0709;04323 P002.0836;04452 P002.0837;07716 P002.0838;08072 P002.0839;07787 P002.0840;08112 P002.0841;11121 P002.0842;11531 P002.0843;07787 P002.0844;08112 P002.0845;11121 P002.0846;11531 P002.0847;11175 P002.0848;11582 P002.0849;11792 P002.0850;11886 P002.0851"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01705 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-671039) 33554432, degreeTerms% "01705 1;01708 -1;04364 -1;04452 -1;07826 -1;08072 -1;07846 -2;08112 -2;11201 -2;11531 -2;11234 -1;11582 -1;11825 -1;11886 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01708 P002.0709;04364 P002.0852;04452 P002.0837;07826 P002.0853;08072 P002.0839;07846 P002.0854;08112 P002.0841;11201 P002.0855;11531 P002.0843;07846 P002.0856;08112 P002.0845;11201 P002.0857;11531 P002.0847;11234 P002.0858;11582 P002.0849;11825 P002.0859;11886 P002.0851"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01705 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (660893) 33554432, degreeTerms% "01705 1;01707 -1;07412 -1;07716 -1;07826 -1;08072 -1;10932 -2;11121 -2;11201 -2;11531 -2;11763 -1;11792 -1;11825 -1;11886 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01707 P002.0709;07412 P002.0860;07716 P002.0838;07826 P002.0853;08072 P002.0839;10932 P002.0870;11121 P002.0842;11201 P002.0855;11531 P002.0843;10932 P002.0871;11121 P002.0846;11201 P002.0857;11531 P002.0847;11763 P002.0863;11792 P002.0850;11825 P002.0859;11886 P002.0851"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 2), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01705 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-2963293) 67108864, degreeTerms% "01705 1;01706 -1;07444 -1;07787 -1;07846 -1;08112 -1;10932 -1;11121 -1;11201 -1;11531 -1;10961 -1;11175 -1;11234 -1;11582 -1;11763 -1;11792 -1;11825 -1;11886 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01706 P002.0763;07444 P002.0864;07787 P002.0840;07846 P002.0854;08112 P002.0841;10932 P002.0870;11121 P002.0842;11201 P002.0855;11531 P002.0843;10961 P002.0865;11175 P002.0848;11234 P002.0858;11582 P002.0849;11763 P002.0863;11792 P002.0850;11825 P002.0859;11886 P002.0851"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def row14 : WeightedRow := ⟨mkRat (-2963293) 67108864, degreeTerms% "01705 1;01706 -1;07444 -1;07787 -1;07846 -1;08112 -1;10932 -1;11121 -1;11201 -1;11531 -1;10961 -1;11175 -1;11234 -1;11582 -1;11763 -1;11792 -1;11825 -1;11886 -1"⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04318 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (845521) 67108864, degreeTerms% "04318 1;04323 -1;16065 -1;16108 -1;17166 -1;17391 -1;17179 -2;17399 -2;19266 -2;19810 -2;19275 -1;19820 -1;20898 -1;21047 -1;17488 -1;17579 -1;20283 -1;20559 -1;20296 -2;20574 -2;21195 -2;21309 -2;21205 -1;21320 -1;21403 -1;21468 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04323 P002.0836;16065 P006.2029;16108 P006.2030;17166 P006.2031;17391 P006.2032;17179 P006.2033;17399 P006.2034;19266 P006.2035;19810 P006.2036;17179 P006.2037;17399 P006.2038;19266 P006.2039;19810 P006.2040;19275 P006.2041;19820 P006.2042;20898 P006.2043;21047 P006.2044;17488 P006.2045;17579 P006.2046;20283 P006.2047;20559 P006.2048;20296 P006.2049;20574 P006.2050;21195 P006.2051;21309 P006.2052;20296 P006.2053;20574 P006.2054;21195 P006.2055;21309 P006.2056;21205 P006.2057;21320 P006.2058;21403 P006.2059;21468 P006.2060"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.DegreeTransfer.Extensions.x4_254_0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows03040
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows03056

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04318 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1215949472044179416123901766741573135) 48576533260022579878717058408018608128, degreeTerms% "04318 1;04322 -1;16089 -1;16108 -1;17321 -1;17391 -1;17328 -2;17399 -2;19726 -2;19810 -2;19736 -1;19820 -1;21026 -1;21047 -1;17547 -1;17579 -1;20463 -1;20559 -1;20478 -2;20574 -2;21275 -2;21309 -2;21282 -1;21320 -1;21434 -1;21468 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04322 P002.0836;16089 P006.2061;16108 P006.2030;17321 P006.2062;17391 P006.2032;17328 P006.2063;17399 P006.2034;19726 P006.2064;19810 P006.2036;17328 P006.2065;17399 P006.2038;19726 P006.2066;19810 P006.2040;19736 P006.2067;19820 P006.2042;21026 P006.2068;21047 P006.2044;17547 P006.2069;17579 P006.2046;20463 P006.2070;20559 P006.2048;20478 P006.2071;20574 P006.2050;21275 P006.2072;21309 P006.2052;20478 P006.2073;20574 P006.2054;21275 P006.2074;21309 P006.2056;21282 P006.2075;21320 P006.2058;21434 P006.2076;21468 P006.2060"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.DegreeTransfer.Extensions.x4_254_1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04318 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1220151447028433370000229430114839681) 16192177753340859959572352802672869376, degreeTerms% "04318 1;04321 -1;17056 -1;17166 -1;17321 -1;17391 -1;19198 -2;19266 -2;19726 -2;19810 -2;20882 -1;20898 -1;21026 -1;21047 -1;20205 -1;20283 -1;20463 -1;20559 -1;21167 -2;21195 -2;21275 -2;21309 -2;21386 -1;21403 -1;21434 -1;21468 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04321 P002.0836;17056 P006.2077;17166 P006.2031;17321 P006.2062;17391 P006.2032;19198 P006.2078;19266 P006.2035;19726 P006.2064;19810 P006.2036;19198 P006.2079;19266 P006.2039;19726 P006.2066;19810 P006.2040;20882 P006.2080;20898 P006.2043;21026 P006.2068;21047 P006.2044;20205 P006.2081;20283 P006.2047;20463 P006.2070;20559 P006.2048;21167 P006.2082;21195 P006.2051;21275 P006.2072;21309 P006.2052;21167 P006.2083;21195 P006.2055;21275 P006.2074;21309 P006.2056;21386 P006.2084;21403 P006.2059;21434 P006.2076;21468 P006.2060"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04318 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1878151) 67108864, degreeTerms% "04318 1;04320 -1;17062 -1;17179 -1;17328 -1;17399 -1;19198 -1;19266 -1;19726 -1;19810 -1;19207 -1;19275 -1;19736 -1;19820 -1;20882 -1;20898 -1;21026 -1;21047 -1;20218 -1;20296 -1;20478 -1;20574 -1;21167 -1;21195 -1;21275 -1;21309 -1;21173 -1;21205 -1;21282 -1;21320 -1;21386 -1;21403 -1;21434 -1;21468 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04320 P006.2085;17062 P006.2086;17179 P006.2033;17328 P006.2063;17399 P006.2034;19198 P006.2078;19266 P006.2035;19726 P006.2064;19810 P006.2036;19207 P006.2087;19275 P006.2041;19736 P006.2067;19820 P006.2042;20882 P006.2080;20898 P006.2043;21026 P006.2068;21047 P006.2044;20218 P006.2088;20296 P006.2049;20478 P006.2071;20574 P006.2050;21167 P006.2082;21195 P006.2051;21275 P006.2072;21309 P006.2052;21173 P006.2089;21205 P006.2057;21282 P006.2075;21320 P006.2058;21386 P006.2084;21403 P006.2059;21434 P006.2076;21468 P006.2060"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.DegreeTransfer.Extensions.x4_254_3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (-1878151) 67108864, degreeTerms% "04318 1;04320 -1;17062 -1;17179 -1;17328 -1;17399 -1;19198 -1;19266 -1;19726 -1;19810 -1;19207 -1;19275 -1;19736 -1;19820 -1;20882 -1;20898 -1;21026 -1;21047 -1;20218 -1;20296 -1;20478 -1;20574 -1;21167 -1;21195 -1;21275 -1;21309 -1;21173 -1;21205 -1;21282 -1;21320 -1;21386 -1;21403 -1;21434 -1;21468 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04318 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-483670517131574877056673932338378855) 12144133315005644969679264602004652032, degreeTerms% "04318 1;04319 -1;17456 -1;17488 -1;17547 -1;17579 -1;20205 -1;20283 -1;20463 -1;20559 -1;20218 -2;20296 -2;20478 -2;20574 -2;21167 -2;21195 -2;21275 -2;21309 -2;21173 -1;21205 -1;21282 -1;21320 -1;21386 -1;21403 -1;21434 -1;21468 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04319 P002.0836;17456 P006.2090;17488 P006.2045;17547 P006.2069;17579 P006.2046;20205 P006.2081;20283 P006.2047;20463 P006.2070;20559 P006.2048;20218 P006.2088;20296 P006.2049;20478 P006.2071;20574 P006.2050;21167 P006.2082;21195 P006.2051;21275 P006.2072;21309 P006.2052;20218 P006.2091;20296 P006.2053;20478 P006.2073;20574 P006.2054;21167 P006.2083;21195 P006.2055;21275 P006.2074;21309 P006.2056;21173 P006.2089;21205 P006.2057;21282 P006.2075;21320 P006.2058;21386 P006.2084;21403 P006.2059;21434 P006.2076;21468 P006.2060"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.DegreeTransfer.Extensions.x4_254_5 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01721 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-417871) 16777216, degreeTerms% "01721 1;01725 -1;04329 -1;04457 -1;07729 -2;08084 -2;11127 -1;11537 -1;07793 -1;08117 -1;11134 -2;11544 -2;11798 -1;11892 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01725 P002.0709;04329 P002.0836;04457 P002.0837;07729 P002.0838;08084 P002.0839;07729 P002.0840;08084 P002.0841;11127 P002.0842;11537 P002.0843;07793 P002.0844;08117 P002.0845;11134 P002.0846;11544 P002.0847;11134 P002.0848;11544 P002.0849;11798 P002.0850;11892 P002.0851"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01721 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-5776827) 67108864, degreeTerms% "01721 1;01724 -1;04370 -1;04457 -1;07833 -2;08084 -2;11207 -1;11537 -1;07852 -1;08117 -1;11214 -2;11544 -2;11830 -1;11892 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01724 P002.0709;04370 P002.0852;04457 P002.0837;07833 P002.0853;08084 P002.0839;07833 P002.0854;08084 P002.0841;11207 P002.0855;11537 P002.0843;07852 P002.0856;08117 P002.0845;11214 P002.0857;11544 P002.0847;11214 P002.0858;11544 P002.0849;11830 P002.0859;11892 P002.0851"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01721 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1779585) 67108864, degreeTerms% "01721 1;01723 -1;07419 -1;07729 -1;07833 -1;08084 -1;10938 -1;11127 -1;11207 -1;11537 -1;10945 -1;11134 -1;11214 -1;11544 -1;11768 -1;11798 -1;11830 -1;11892 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01723 P002.0866;07419 P002.0860;07729 P002.0838;07833 P002.0853;08084 P002.0839;10938 P002.0861;11127 P002.0842;11207 P002.0855;11537 P002.0843;10945 P002.0862;11134 P002.0846;11214 P002.0857;11544 P002.0847;11768 P002.0867;11798 P002.0850;11830 P002.0859;11892 P002.0851"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-1779585) 67108864, degreeTerms% "01721 1;01723 -1;07419 -1;07729 -1;07833 -1;08084 -1;10938 -1;11127 -1;11207 -1;11537 -1;10945 -1;11134 -1;11214 -1;11544 -1;11768 -1;11798 -1;11830 -1;11892 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨126, (0, 2), (0, 3), #[1, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01721 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-711775) 8388608, degreeTerms% "01721 1;01722 -1;07450 -1;07793 -1;07852 -1;08117 -1;10945 -2;11134 -2;11214 -2;11544 -2;11768 -1;11798 -1;11830 -1;11892 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01722 P002.0709;07450 P002.0868;07793 P002.0844;07852 P002.0856;08117 P002.0845;10945 P002.0862;11134 P002.0846;11214 P002.0857;11544 P002.0847;10945 P002.0865;11134 P002.0848;11214 P002.0858;11544 P002.0849;11768 P002.0867;11798 P002.0850;11830 P002.0859;11892 P002.0851"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00126.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04324 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (607125) 16777216, degreeTerms% "04324 1;04329 -1;16066 -1;16109 -1;17168 -2;17393 -2;19267 -1;19811 -1;17180 -1;17400 -1;19268 -2;19812 -2;20899 -1;21048 -1;17489 -1;17580 -1;20285 -2;20561 -2;21196 -1;21310 -1;20297 -1;20575 -1;21197 -2;21311 -2;21404 -1;21469 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04329 P002.0836;16066 P006.2029;16109 P006.2030;17168 P006.2031;17393 P006.2032;17168 P006.2033;17393 P006.2034;19267 P006.2035;19811 P006.2036;17180 P006.2037;17400 P006.2038;19268 P006.2039;19812 P006.2040;19268 P006.2041;19812 P006.2042;20899 P006.2043;21048 P006.2044;17489 P006.2045;17580 P006.2046;20285 P006.2047;20561 P006.2048;20285 P006.2049;20561 P006.2050;21196 P006.2051;21310 P006.2052;20297 P006.2053;20575 P006.2054;21197 P006.2055;21311 P006.2056;21197 P006.2057;21311 P006.2058;21404 P006.2059;21469 P006.2060"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.DegreeTransfer.Extensions.x4_254_0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04324 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-742492890898164951086163426069176935) 6928187166872959493434445777785061376, degreeTerms% "04324 1;04328 -1;16090 -1;16109 -1;17322 -2;17393 -2;19727 -1;19811 -1;17329 -1;17400 -1;19728 -2;19812 -2;21027 -1;21048 -1;17548 -1;17580 -1;20465 -2;20561 -2;21276 -1;21310 -1;20479 -1;20575 -1;21277 -2;21311 -2;21435 -1;21469 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04328 P002.0836;16090 P006.2061;16109 P006.2030;17322 P006.2062;17393 P006.2032;17322 P006.2063;17393 P006.2034;19727 P006.2064;19811 P006.2036;17329 P006.2065;17400 P006.2038;19728 P006.2066;19812 P006.2040;19728 P006.2067;19812 P006.2042;21027 P006.2068;21048 P006.2044;17548 P006.2069;17580 P006.2046;20465 P006.2070;20561 P006.2048;20465 P006.2071;20561 P006.2050;21276 P006.2072;21310 P006.2052;20479 P006.2073;20575 P006.2054;21277 P006.2092;21311 P006.2056;21277 P006.2075;21311 P006.2058;21435 P006.2076;21469 P006.2060"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.DegreeTransfer.Extensions.x4_254_1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04324 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1932533) 67108864, degreeTerms% "04324 1;04327 -1;17057 -1;17168 -1;17322 -1;17393 -1;19199 -1;19267 -1;19727 -1;19811 -1;19200 -1;19268 -1;19728 -1;19812 -1;20883 -1;20899 -1;21027 -1;21048 -1;20207 -1;20285 -1;20465 -1;20561 -1;21168 -1;21196 -1;21276 -1;21310 -1;21169 -1;21197 -1;21277 -1;21311 -1;21387 -1;21404 -1;21435 -1;21469 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04327 P006.2093;17057 P006.2077;17168 P006.2031;17322 P006.2062;17393 P006.2032;19199 P006.2078;19267 P006.2035;19727 P006.2064;19811 P006.2036;19200 P006.2079;19268 P006.2039;19728 P006.2066;19812 P006.2040;20883 P006.2080;20899 P006.2043;21027 P006.2068;21048 P006.2044;20207 P006.2081;20285 P006.2047;20465 P006.2070;20561 P006.2048;21168 P006.2082;21196 P006.2051;21276 P006.2072;21310 P006.2052;21169 P006.2094;21197 P006.2055;21277 P006.2092;21311 P006.2056;21387 P006.2084;21404 P006.2059;21435 P006.2076;21469 P006.2060"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.DegreeTransfer.Extensions.x4_254_2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-1932533) 67108864, degreeTerms% "04324 1;04327 -1;17057 -1;17168 -1;17322 -1;17393 -1;19199 -1;19267 -1;19727 -1;19811 -1;19200 -1;19268 -1;19728 -1;19812 -1;20883 -1;20899 -1;21027 -1;21048 -1;20207 -1;20285 -1;20465 -1;20561 -1;21168 -1;21196 -1;21276 -1;21310 -1;21169 -1;21197 -1;21277 -1;21311 -1;21387 -1;21404 -1;21435 -1;21469 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04324 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1037687) 8388608, degreeTerms% "04324 1;04326 -1;17063 -1;17180 -1;17329 -1;17400 -1;19200 -2;19268 -2;19728 -2;19812 -2;20883 -1;20899 -1;21027 -1;21048 -1;20219 -1;20297 -1;20479 -1;20575 -1;21169 -2;21197 -2;21277 -2;21311 -2;21387 -1;21404 -1;21435 -1;21469 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04326 P002.0836;17063 P006.2095;17180 P006.2037;17329 P006.2065;17400 P006.2038;19200 P006.2079;19268 P006.2039;19728 P006.2066;19812 P006.2040;19200 P006.2087;19268 P006.2041;19728 P006.2067;19812 P006.2042;20883 P006.2080;20899 P006.2043;21027 P006.2068;21048 P006.2044;20219 P006.2091;20297 P006.2053;20479 P006.2073;20575 P006.2054;21169 P006.2094;21197 P006.2055;21277 P006.2092;21311 P006.2056;21169 P006.2089;21197 P006.2057;21277 P006.2075;21311 P006.2058;21387 P006.2084;21404 P006.2059;21435 P006.2076;21469 P006.2060"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.DegreeTransfer.Extensions.x4_254_4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨254, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v04324 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2198969) 67108864, degreeTerms% "04324 1;04325 -1;17457 -1;17489 -1;17548 -1;17580 -1;20207 -2;20285 -2;20465 -2;20561 -2;21168 -1;21196 -1;21276 -1;21310 -1;20219 -1;20297 -1;20479 -1;20575 -1;21169 -2;21197 -2;21277 -2;21311 -2;21387 -1;21404 -1;21435 -1;21469 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "04325 P002.0836;17457 P006.2090;17489 P006.2045;17548 P006.2069;17580 P006.2046;20207 P006.2081;20285 P006.2047;20465 P006.2070;20561 P006.2048;20207 P006.2088;20285 P006.2049;20465 P006.2071;20561 P006.2050;21168 P006.2082;21196 P006.2051;21276 P006.2072;21310 P006.2052;20219 P006.2091;20297 P006.2053;20479 P006.2073;20575 P006.2054;21169 P006.2094;21197 P006.2055;21277 P006.2092;21311 P006.2056;21169 P006.2089;21197 P006.2057;21277 P006.2075;21311 P006.2058;21387 P006.2084;21404 P006.2059;21435 P006.2076;21469 P006.2060"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.DegreeTransfer.Extensions.x4_254_5 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows03056
end
