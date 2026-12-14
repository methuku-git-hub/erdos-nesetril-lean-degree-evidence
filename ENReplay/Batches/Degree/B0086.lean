module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.R002
public import ENReplay.DegreeTransfer.R003
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P029
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P037
public import ENReplay.Keys.P038
public import ENReplay.Keys.P039
public import ENReplay.Keys.P041
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P045
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import ENReplay.Keys.P009
public import ENReplay.Keys.P014
public import ENReplay.Keys.P021

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05504

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05318 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (203693) 33554432, degreeTerms% "05318 1;05322 -1;16884 -1;17096 -1;18415 -1;18586 -1;21877 -1;22007 -1;22557 -1;22632 -1;19072 -1;19243 -1;22775 -1;22863 -1;26185 -1;26251 -1;26866 -1;26944 -1;24659 -1;24836 -1;25798 -1;26472 -1;28159 -1;28225 -1;28943 -1;28989 -1;27837 -1;27903 -1;29027 -1;29070 -1;29400 -1;29478 -1;29556 -1;29647 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05322 R002.0936;16884 R003.1010;17096 R002.0939;18415 R003.1002;18586 R002.0940;21877 R003.0986;22007 R002.0943;22557 R003.1003;22632 R002.0944;19072 R003.0987;19243 R002.0947;22775 R003.0974;22863 R002.0948;26185 R003.0988;26251 R002.0951;26866 R003.0976;26944 R002.0952;24659 R003.1011;24836 R002.0955;25798 R003.0978;26472 R002.0956;28159 R003.0990;28225 R002.0959;28943 R003.0980;28989 R003.0960;27837 R003.0991;27903 R003.0963;29027 R003.0982;29070 R003.0964;29400 R003.0992;29478 R003.0967;29556 R003.0984;29647 R003.0968"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05318 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (138643) 67108864, degreeTerms% "05318 1;05321 -1;17948 -1;18168 -1;18479 -1;18896 -1;21877 -1;22007 -1;22557 -1;22632 -1;25676 -1;25708 -1;25879 -1;25935 -1;26185 -1;26251 -1;26866 -1;26944 -1;25993 -1;26555 -1;26127 -1;26676 -1;28159 -1;28225 -1;28943 -1;28989 -1;29124 -1;29190 -1;29256 -1;29334 -1;29400 -1;29478 -1;29556 -1;29647 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05321 R002.0936;17948 R003.1008;18168 R002.0941;18479 R003.0971;18896 R002.0942;21877 R003.0986;22007 R002.0943;22557 R003.1003;22632 R002.0944;25676 R003.1009;25708 R002.0949;25879 R003.0975;25935 R002.0950;26185 R003.0988;26251 R002.0951;26866 R003.0976;26944 R002.0952;25993 R003.0995;26555 R002.0957;26127 R003.0979;26676 R002.0958;28159 R003.0990;28225 R002.0959;28943 R003.0980;28989 R003.0960;29124 R003.0996;29190 R003.0965;29256 R003.0983;29334 R003.0966;29400 R003.0992;29478 R003.0967;29556 R003.0984;29647 R003.0968"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05318 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (153973) 33554432, degreeTerms% "05318 1;05320 -1;18138 -1;18324 -1;22125 -1;22300 -1;19072 -1;19243 -1;22775 -1;22863 -1;25676 -1;25708 -1;25879 -1;25935 -1;26185 -1;26251 -1;26866 -1;26944 -1;27531 -1;27586 -1;28336 -1;28402 -1;27837 -1;27903 -1;29027 -1;29070 -1;29124 -1;29190 -1;29256 -1;29334 -1;29400 -1;29478 -1;29556 -1;29647 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05320 R002.0936;18138 R003.0997;18324 R002.0945;22125 R003.0973;22300 R002.0946;19072 R003.0987;19243 R002.0947;22775 R003.0974;22863 R002.0948;25676 R003.1009;25708 R002.0949;25879 R003.0975;25935 R002.0950;26185 R003.0988;26251 R002.0951;26866 R003.0976;26944 R002.0952;27531 R003.0998;27586 R003.0961;28336 R003.0981;28402 R003.0962;27837 R003.0991;27903 R003.0963;29027 R003.0982;29070 R003.0964;29124 R003.0996;29190 R003.0965;29256 R003.0983;29334 R003.0966;29400 R003.0992;29478 R003.0967;29556 R003.0984;29647 R003.0968"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05318 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (52615) 8388608, degreeTerms% "05318 1;05319 -1;21835 -1;24187 -1;22241 -1;24249 -1;24659 -1;24836 -1;25798 -1;26472 -1;25993 -1;26555 -1;26127 -1;26676 -1;28159 -1;28225 -1;28943 -1;28989 -1;27531 -1;27586 -1;28336 -1;28402 -1;27837 -1;27903 -1;29027 -1;29070 -1;29124 -1;29190 -1;29256 -1;29334 -1;29400 -1;29478 -1;29556 -1;29647 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05319 R002.0936;21835 R003.0999;24187 R002.0953;22241 R003.0977;24249 R002.0954;24659 R003.1011;24836 R002.0955;25798 R003.0978;26472 R002.0956;25993 R003.0995;26555 R002.0957;26127 R003.0979;26676 R002.0958;28159 R003.0990;28225 R002.0959;28943 R003.0980;28989 R003.0960;27531 R003.0998;27586 R003.0961;28336 R003.0981;28402 R003.0962;27837 R003.0991;27903 R003.0963;29027 R003.0982;29070 R003.0964;29124 R003.0996;29190 R003.0965;29256 R003.0983;29334 R003.0966;29400 R003.0992;29478 R003.0967;29556 R003.0984;29647 R003.0968"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02191 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4097717) 67108864, degreeTerms% "02191 1;02195 -1;05331 -1;06569 -1;07558 -1;09026 -1;08773 -1;09282 -1;12077 -1;12196 -1;09973 -1;12727 -1;11064 -1;13457 -1;13582 -1;13785 -1;14022 -1;14298 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02195 P003.0966;05331 P003.0983;06569 P003.0968;07558 P003.0984;09026 P003.0970;08773 P003.0985;09282 P003.0972;12077 P003.0986;12196 P003.0974;09973 P003.0987;12727 P003.0999;11064 P003.0988;13457 P003.1000;13582 P003.0989;13785 P003.0980;14022 P003.0990;14298 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02191 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-397147) 33554432, degreeTerms% "02191 1;02200 -1;04618 -1;06569 -1;06582 -1;09026 -1;06751 -1;09282 -1;09294 -1;12196 -1;12369 -1;12727 -1;12731 -1;13457 -1;12950 -1;13785 -1;13797 -1;14298 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02200 P003.0966;04618 P003.0967;06569 P003.0968;06582 P003.0969;09026 P003.0970;06751 P003.0971;09282 P003.0972;09294 P003.0973;12196 P003.0974;12369 P003.0975;12727 P003.0999;12731 P003.0977;13457 P003.1000;12950 P003.0979;13785 P003.0980;13797 P003.0981;14298 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02191 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2771079) 67108864, degreeTerms% "02191 1;02194 -1;05399 -1;07558 -1;06582 -1;09026 -1;08792 -1;12077 -1;09294 -1;12196 -1;10021 -1;11064 -1;12731 -1;13457 -1;13594 -1;14022 -1;13797 -1;14298 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02194 P003.0966;05399 P003.0991;06582 P003.0969;07558 P003.0984;09026 P003.0970;08792 P003.0992;09294 P003.0973;12077 P003.0986;12196 P003.0974;10021 P003.0993;12731 P003.0977;11064 P003.0988;13457 P003.1000;13594 P003.0994;13797 P003.0981;14022 P003.0990;14298 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02191 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-3363415) 33554432, degreeTerms% "02191 1;02193 -1;05854 -1;08773 -1;06751 -1;09282 -1;08792 -1;12077 -1;09294 -1;12196 -1;12769 -1;13582 -1;12950 -1;13785 -1;13594 -1;14022 -1;13797 -1;14298 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02193 P003.0966;05854 P003.1006;06751 P003.0971;08773 P003.0985;09282 P003.0972;08792 P003.0992;09294 P003.0973;12077 P003.0986;12196 P003.0974;12769 P003.1003;12950 P003.0979;13582 P003.0989;13785 P003.0980;13594 P003.0994;13797 P003.0981;14022 P003.0990;14298 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02191 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-473815) 16777216, degreeTerms% "02191 1;02192 -1;08568 -1;09973 -1;12369 -1;12727 -1;10021 -1;11064 -1;12731 -1;13457 -1;12769 -1;13582 -1;12950 -1;13785 -1;13594 -1;14022 -1;13797 -1;14298 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02192 P003.0966;08568 P003.0997;12369 P003.0975;09973 P003.0987;12727 P003.0999;10021 P003.0993;12731 P003.0977;11064 P003.0988;13457 P003.1000;12769 P003.1003;12950 P003.0979;13582 P003.0989;13785 P003.0980;13594 P003.0994;13797 P003.0981;14022 P003.0990;14298 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05325 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2337893) 67108864, degreeTerms% "05325 1;05331 -1;16320 -1;16991 -1;17099 -1;18588 -1;18169 -1;18897 -1;22008 -1;22633 -1;18326 -1;22303 -1;19245 -1;22866 -1;25709 -1;25936 -1;26253 -1;26945 -1;24193 -1;24254 -1;24839 -1;26478 -1;26563 -1;26684 -1;28226 -1;28990 -1;27588 -1;28404 -1;27905 -1;29072 -1;29191 -1;29335 -1;29479 -1;29648 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05331 R002.0936;16320 R002.0937;16991 R002.0938;17099 R002.0939;18588 R002.0940;18169 R002.0941;18897 R002.0942;22008 R002.0943;22633 R002.0944;18326 R002.0945;22303 R002.0946;19245 R002.0947;22866 R002.0948;25709 R002.0949;25936 R002.0950;26253 R002.0951;26945 R002.0952;24193 R002.0953;24254 R003.1000;24839 R002.0955;26478 R003.1001;26563 R002.0957;26684 R002.0958;28226 R002.0959;28990 R003.0960;27588 R003.0961;28404 R003.0962;27905 R003.0963;29072 R003.0964;29191 R003.0965;29335 R003.0966;29479 R003.0967;29648 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05325 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (240543) 16777216, degreeTerms% "05325 1;05330 -1;16453 -1;16991 -1;18422 -1;18588 -1;18492 -1;18897 -1;22565 -1;22633 -1;22127 -1;22303 -1;22779 -1;22866 -1;25880 -1;25936 -1;26867 -1;26945 -1;22254 -1;24254 -1;25813 -1;26478 -1;26134 -1;26684 -1;28944 -1;28990 -1;28338 -1;28404 -1;29029 -1;29072 -1;29257 -1;29335 -1;29557 -1;29648 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05330 R002.0936;16453 R003.0969;16991 R002.0938;18422 R003.0970;18588 R002.0940;18492 R003.0971;18897 R002.0942;22565 R003.0972;22633 R002.0944;22127 R003.0973;22303 R002.0946;22779 R003.0974;22866 R002.0948;25880 R003.0975;25936 R002.0950;26867 R003.0976;26945 R002.0952;22254 R003.0977;24254 R003.1000;25813 R003.0978;26478 R003.1001;26134 R003.0979;26684 R002.0958;28944 R003.0980;28990 R003.0960;28338 R003.0981;28404 R003.0962;29029 R003.0982;29072 R003.0964;29257 R003.0983;29335 R003.0966;29557 R003.0984;29648 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05325 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-349099) 67108864, degreeTerms% "05325 1;05329 -1;16891 -1;17099 -1;18422 -1;18588 -1;21878 -1;22008 -1;22565 -1;22633 -1;19075 -1;19245 -1;22779 -1;22866 -1;26187 -1;26253 -1;26867 -1;26945 -1;24670 -1;24839 -1;25813 -1;26478 -1;28160 -1;28226 -1;28944 -1;28990 -1;27839 -1;27905 -1;29029 -1;29072 -1;29401 -1;29479 -1;29557 -1;29648 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05329 R002.0936;16891 R003.0985;17099 R002.0939;18422 R003.0970;18588 R002.0940;21878 R003.0986;22008 R002.0943;22565 R003.0972;22633 R002.0944;19075 R003.0987;19245 R002.0947;22779 R003.0974;22866 R002.0948;26187 R003.0988;26253 R002.0951;26867 R003.0976;26945 R002.0952;24670 R003.0989;24839 R002.0955;25813 R003.0978;26478 R003.1001;28160 R003.0990;28226 R002.0959;28944 R003.0980;28990 R003.0960;27839 R003.0991;27905 R003.0963;29029 R003.0982;29072 R003.0964;29401 R003.0992;29479 R003.0967;29557 R003.0984;29648 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05325 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-39369) 8388608, degreeTerms% "05325 1;05328 -1;17949 -1;18169 -1;18492 -1;18897 -1;21878 -1;22008 -1;22565 -1;22633 -1;25674 -1;25709 -1;25880 -1;25936 -1;26187 -1;26253 -1;26867 -1;26945 -1;26000 -1;26563 -1;26134 -1;26684 -1;28160 -1;28226 -1;28944 -1;28990 -1;29125 -1;29191 -1;29257 -1;29335 -1;29401 -1;29479 -1;29557 -1;29648 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05328 R002.0936;17949 R003.1008;18169 R002.0941;18492 R003.0971;18897 R002.0942;21878 R003.0986;22008 R002.0943;22565 R003.0972;22633 R002.0944;25674 R003.1009;25709 R002.0949;25880 R003.0975;25936 R002.0950;26187 R003.0988;26253 R002.0951;26867 R003.0976;26945 R002.0952;26000 R003.0995;26563 R002.0957;26134 R003.0979;26684 R002.0958;28160 R003.0990;28226 R002.0959;28944 R003.0980;28990 R003.0960;29125 R003.0996;29191 R003.0965;29257 R003.0983;29335 R003.0966;29401 R003.0992;29479 R003.0967;29557 R003.0984;29648 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05325 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-883321) 33554432, degreeTerms% "05325 1;05327 -1;18136 -1;18326 -1;22127 -1;22303 -1;19075 -1;19245 -1;22779 -1;22866 -1;25674 -1;25709 -1;25880 -1;25936 -1;26187 -1;26253 -1;26867 -1;26945 -1;27533 -1;27588 -1;28338 -1;28404 -1;27839 -1;27905 -1;29029 -1;29072 -1;29125 -1;29191 -1;29257 -1;29335 -1;29401 -1;29479 -1;29557 -1;29648 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05327 R002.0936;18136 R003.0997;18326 R002.0945;22127 R003.0973;22303 R002.0946;19075 R003.0987;19245 R002.0947;22779 R003.0974;22866 R002.0948;25674 R003.1009;25709 R002.0949;25880 R003.0975;25936 R002.0950;26187 R003.0988;26253 R002.0951;26867 R003.0976;26945 R002.0952;27533 R003.0998;27588 R003.0961;28338 R003.0981;28404 R003.0962;27839 R003.0991;27905 R003.0963;29029 R003.0982;29072 R003.0964;29125 R003.0996;29191 R003.0965;29257 R003.0983;29335 R003.0966;29401 R003.0992;29479 R003.0967;29557 R003.0984;29648 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05325 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (368143) 33554432, degreeTerms% "05325 1;05326 -1;21841 -1;24193 -1;22254 -1;24254 -1;24670 -1;24839 -1;25813 -1;26478 -1;26000 -1;26563 -1;26134 -1;26684 -1;28160 -1;28226 -1;28944 -1;28990 -1;27533 -1;27588 -1;28338 -1;28404 -1;27839 -1;27905 -1;29029 -1;29072 -1;29125 -1;29191 -1;29257 -1;29335 -1;29401 -1;29479 -1;29557 -1;29648 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05326 R002.0936;21841 R003.0999;24193 R002.0953;22254 R003.0977;24254 R003.1000;24670 R003.0989;24839 R002.0955;25813 R003.0978;26478 R003.1001;26000 R003.0995;26563 R002.0957;26134 R003.0979;26684 R002.0958;28160 R003.0990;28226 R002.0959;28944 R003.0980;28990 R003.0960;27533 R003.0998;27588 R003.0961;28338 R003.0981;28404 R003.0962;27839 R003.0991;27905 R003.0963;29029 R003.0982;29072 R003.0964;29125 R003.0996;29191 R003.0965;29257 R003.0983;29335 R003.0966;29401 R003.0992;29479 R003.0967;29557 R003.0984;29648 R003.0968"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00645 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-687149) 33554432, degreeTerms% "00645 1;00651 -1;01595 -1;03019 -1;01815 -1;03489 -1;02878 -1;03579 -1;03404 -1;03741 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00651 P001.0478;01595 P002.0768;01815 P002.0909;02878 P002.0821;03404 P002.0771;03019 P002.0829;03489 P003.1007;03579 P002.0822;03741 P002.0775"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05504
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05520

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00645 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-138913) 8388608, degreeTerms% "00645 1;00646 -1;02274 -1;03019 -1;03013 -1;03489 -1;03119 -1;03579 -1;03569 -1;03741 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00646 P001.0478;02274 P002.0814;03013 P002.0820;03019 P002.0829;03489 P003.1007;03119 P002.0781;03569 P002.0813;03579 P002.0822;03741 P002.0775"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00645 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2095775) 67108864, degreeTerms% "00645 1;00655 -1;01590 -1;01815 -1;03013 -1;03489 -1;02869 -1;03404 -1;03569 -1;03741 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00655 P001.0478;01590 P002.0776;01815 P002.0909;02869 P002.0817;03404 P002.0771;03013 P002.0820;03489 P003.1007;03569 P002.0813;03741 P002.0775"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00645 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1470013) 67108864, degreeTerms% "00645 1;00648 -1;02057 -1;02878 -1;03119 -1;03579 -1;02869 -1;03404 -1;03569 -1;03741 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00648 P001.0478;02057 P002.0780;02869 P002.0817;02878 P002.0821;03404 P002.0771;03119 P002.0781;03569 P002.0813;03579 P002.0822;03741 P002.0775"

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
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02266 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-431273) 16777216, degreeTerms% "02266 1;02269 -1;05338 -1;06632 -1;07546 -1;09086 -1;08829 -1;09316 -1;12118 -1;12233 -1;09966 -1;12723 -1;11057 -1;13453 -1;13615 -1;13818 -1;14048 -1;14324 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02269 P003.0966;05338 P003.0991;06632 P003.0969;07546 P003.0984;09086 P003.0970;08829 P003.0992;09316 P003.0973;12118 P003.0986;12233 P003.0974;09966 P003.0993;12723 P003.1002;11057 P003.0988;13453 P003.0978;13615 P003.0994;13818 P003.0981;14048 P003.0990;14324 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02266 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-47665) 1048576, degreeTerms% "02266 1;02274 -1;04640 -1;06632 -1;06631 -1;09086 -1;06776 -1;09316 -1;09314 -1;12233 -1;12443 -1;12723 -1;12722 -1;13453 -1;13013 -1;13818 -1;13816 -1;14324 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02274 P003.0966;04640 P003.0967;06631 P003.0968;06632 P003.0969;09086 P003.0970;06776 P003.0971;09314 P003.0972;09316 P003.0973;12233 P003.0974;12443 P003.0975;12722 P003.0976;12723 P003.1002;13453 P003.0978;13013 P003.0979;13816 P003.0980;13818 P003.0981;14324 P003.0982"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02266 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-780161) 33554432, degreeTerms% "02266 1;02270 -1;05336 -1;07546 -1;06631 -1;09086 -1;08827 -1;12118 -1;09314 -1;12233 -1;09965 -1;11057 -1;12722 -1;13453 -1;13613 -1;14048 -1;13816 -1;14324 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02270 P003.0966;05336 P003.0983;06631 P003.0968;07546 P003.0984;09086 P003.0970;08827 P003.0985;09314 P003.0972;12118 P003.0986;12233 P003.0974;09965 P003.0987;12722 P003.0976;11057 P003.0988;13453 P003.0978;13613 P003.0989;13816 P003.0980;14048 P003.0990;14324 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02266 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-385493) 16777216, degreeTerms% "02266 1;02268 -1;05831 -1;08829 -1;06776 -1;09316 -1;08827 -1;12118 -1;09314 -1;12233 -1;12755 -1;13615 -1;13013 -1;13818 -1;13613 -1;14048 -1;13816 -1;14324 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02268 P003.0966;05831 P003.1006;06776 P003.0971;08827 P003.0985;09314 P003.0972;08829 P003.0992;09316 P003.0973;12118 P003.0986;12233 P003.0974;12755 P003.1003;13013 P003.0979;13613 P003.0989;13816 P003.0980;13615 P003.0994;13818 P003.0981;14048 P003.0990;14324 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 3), (2, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02266 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-617735) 67108864, degreeTerms% "02266 1;02267 -1;08654 -1;09966 -1;12443 -1;12723 -1;09965 -1;11057 -1;12722 -1;13453 -1;12755 -1;13615 -1;13013 -1;13818 -1;13613 -1;14048 -1;13816 -1;14324 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02267 P003.0966;08654 P003.0997;12443 P003.0975;09965 P003.0987;12722 P003.0976;09966 P003.0993;12723 P003.1002;11057 P003.0988;13453 P003.0978;12755 P003.1003;13013 P003.0979;13613 P003.0989;13816 P003.0980;13615 P003.0994;13818 P003.0981;14048 P003.0990;14324 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01581 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-118445) 8388608, degreeTerms% "01581 1;01595 -1;04170 -1;05778 -1;04414 -1;06932 -1;05722 -1;08504 -1;06884 -1;09427 -1;07368 -1;10174 -1;08002 -1;10868 -1;10125 -1;11383 -1;10812 -1;11720 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01595 P002.0776;04170 P002.0782;04414 R003.1004;05722 P002.0823;06884 P002.0785;05778 P002.0824;06932 R003.1005;08504 P002.0815;09427 P002.0789;07368 P002.0790;08002 P002.0791;10125 P002.0792;10812 P002.0793;10174 P002.0825;10868 P002.0826;11383 P002.0796;11720 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01581 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1115247) 67108864, degreeTerms% "01581 1;01583 -1;05337 -1;05778 -1;06540 -1;06932 -1;08368 -1;08504 -1;09246 -1;09427 -1;09963 -1;10174 -1;10603 -1;10868 -1;11158 -1;11383 -1;11565 -1;11720 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01583 P002.0776;05337 P002.0816;05778 P002.0824;06540 P002.0800;06932 R003.1005;08368 P002.0808;08504 P002.0815;09246 P002.0801;09427 P002.0789;09963 P002.0812;10174 P002.0825;10603 P002.0804;10868 P002.0826;11158 P002.0810;11383 P002.0796;11565 P002.0805;11720 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01581 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-231875) 8388608, degreeTerms% "01581 1;01590 -1;04294 -1;04414 -1;06540 -1;06932 -1;06482 -1;06884 -1;09246 -1;09427 -1;07692 -1;08002 -1;10603 -1;10868 -1;10503 -1;10812 -1;11565 -1;11720 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01590 P002.0776;04294 P002.0798;04414 R003.1004;06482 P002.0799;06884 P002.0785;06540 P002.0800;06932 R003.1005;09246 P002.0801;09427 P002.0789;07692 P002.0802;08002 P002.0791;10503 P002.0803;10812 P002.0793;10603 P002.0804;10868 P002.0826;11565 P002.0805;11720 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01581 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-279415) 8388608, degreeTerms% "01581 1;01586 -1;05244 -1;05722 -1;08368 -1;08504 -1;06482 -1;06884 -1;09246 -1;09427 -1;09877 -1;10125 -1;11158 -1;11383 -1;10503 -1;10812 -1;11565 -1;11720 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01586 P002.0776;05244 P002.0807;05722 P002.0823;06482 P002.0799;06884 P002.0785;08368 P002.0808;08504 P002.0815;09246 P002.0801;09427 P002.0789;09877 P002.0809;10125 P002.0792;10503 P002.0803;10812 P002.0793;11158 P002.0810;11383 P002.0796;11565 P002.0805;11720 P002.0797"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01581 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-114311) 16777216, degreeTerms% "01581 1;01582 -1;07169 -1;07368 -1;09963 -1;10174 -1;07692 -1;08002 -1;10603 -1;10868 -1;09877 -1;10125 -1;11158 -1;11383 -1;10503 -1;10812 -1;11565 -1;11720 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01582 P002.0776;07169 P002.0811;07368 P002.0790;07692 P002.0802;08002 P002.0791;09877 P002.0809;10125 P002.0792;10503 P002.0803;10812 P002.0793;09963 P002.0812;10174 P002.0825;10603 P002.0804;10868 P002.0826;11158 P002.0810;11383 P002.0796;11565 P002.0805;11720 P002.0797"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05332 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (875283) 67108864, degreeTerms% "05332 1;05338 -1;16321 -1;16992 -1;17097 -1;18590 -1;18170 -1;18898 -1;22009 -1;22635 -1;18325 -1;22301 -1;19244 -1;22864 -1;25712 -1;25939 -1;26252 -1;26946 -1;24207 -1;24265 -1;24838 -1;26492 -1;26581 -1;26702 -1;28227 -1;28991 -1;27587 -1;28403 -1;27904 -1;29071 -1;29192 -1;29336 -1;29480 -1;29649 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05338 R002.0936;16321 R002.0937;16992 R002.0938;17097 R002.0939;18590 R002.0940;18170 R002.0941;18898 R002.0942;22009 R002.0943;22635 R002.0944;18325 R002.0945;22301 R002.0946;19244 R002.0947;22864 R002.0948;25712 R002.0949;25939 R002.0950;26252 R002.0951;26946 R002.0952;24207 R002.0953;24265 R003.1000;24838 R002.0955;26492 R003.1001;26581 R002.0957;26702 R002.0958;28227 R002.0959;28991 R003.0960;27587 R003.0961;28403 R003.0962;27904 R003.0963;29071 R003.0964;29192 R003.0965;29336 R003.0966;29480 R003.0967;29649 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05332 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (260867) 67108864, degreeTerms% "05332 1;05337 -1;16462 -1;16992 -1;18424 -1;18590 -1;18500 -1;18898 -1;22567 -1;22635 -1;22126 -1;22301 -1;22777 -1;22864 -1;25883 -1;25939 -1;26868 -1;26946 -1;22269 -1;24265 -1;25830 -1;26492 -1;26144 -1;26702 -1;28945 -1;28991 -1;28337 -1;28403 -1;29028 -1;29071 -1;29258 -1;29336 -1;29558 -1;29649 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05337 R002.0936;16462 R003.0969;16992 R002.0938;18424 R003.0970;18590 R002.0940;18500 R003.0971;18898 R002.0942;22567 R003.0972;22635 R002.0944;22126 R003.0973;22301 R002.0946;22777 R003.0974;22864 R002.0948;25883 R003.0975;25939 R002.0950;26868 R003.0976;26946 R002.0952;22269 R003.0977;24265 R003.1000;25830 R003.0978;26492 R003.1001;26144 R003.0979;26702 R002.0958;28945 R003.0980;28991 R003.0960;28337 R003.0981;28403 R003.0962;29028 R003.0982;29071 R003.0964;29258 R003.0983;29336 R003.0966;29558 R003.0984;29649 R003.0968"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05332 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-558423) 33554432, degreeTerms% "05332 1;05336 -1;16889 -1;17097 -1;18424 -1;18590 -1;21879 -1;22009 -1;22567 -1;22635 -1;19074 -1;19244 -1;22777 -1;22864 -1;26186 -1;26252 -1;26868 -1;26946 -1;24669 -1;24838 -1;25830 -1;26492 -1;28161 -1;28227 -1;28945 -1;28991 -1;27838 -1;27904 -1;29028 -1;29071 -1;29402 -1;29480 -1;29558 -1;29649 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05336 R002.0936;16889 R003.0985;17097 R002.0939;18424 R003.0970;18590 R002.0940;21879 R003.0986;22009 R002.0943;22567 R003.0972;22635 R002.0944;19074 R003.0987;19244 R002.0947;22777 R003.0974;22864 R002.0948;26186 R003.0988;26252 R002.0951;26868 R003.0976;26946 R002.0952;24669 R003.0989;24838 R002.0955;25830 R003.0978;26492 R003.1001;28161 R003.0990;28227 R002.0959;28945 R003.0980;28991 R003.0960;27838 R003.0991;27904 R003.0963;29028 R003.0982;29071 R003.0964;29402 R003.0992;29480 R003.0967;29558 R003.0984;29649 R003.0968"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05520
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05536

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05332 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-340101) 33554432, degreeTerms% "05332 1;05335 -1;17946 -1;18170 -1;18500 -1;18898 -1;21879 -1;22009 -1;22567 -1;22635 -1;25672 -1;25712 -1;25883 -1;25939 -1;26186 -1;26252 -1;26868 -1;26946 -1;26010 -1;26581 -1;26144 -1;26702 -1;28161 -1;28227 -1;28945 -1;28991 -1;29126 -1;29192 -1;29258 -1;29336 -1;29402 -1;29480 -1;29558 -1;29649 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05335 R002.0936;17946 R003.1008;18170 R002.0941;18500 R003.0971;18898 R002.0942;21879 R003.0986;22009 R002.0943;22567 R003.0972;22635 R002.0944;25672 R003.1009;25712 R002.0949;25883 R003.0975;25939 R002.0950;26186 R003.0988;26252 R002.0951;26868 R003.0976;26946 R002.0952;26010 R003.0995;26581 R002.0957;26144 R003.0979;26702 R002.0958;28161 R003.0990;28227 R002.0959;28945 R003.0980;28991 R003.0960;29126 R003.0996;29192 R003.0965;29258 R003.0983;29336 R003.0966;29402 R003.0992;29480 R003.0967;29558 R003.0984;29649 R003.0968"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05332 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-140867) 16777216, degreeTerms% "05332 1;05334 -1;18139 -1;18325 -1;22126 -1;22301 -1;19074 -1;19244 -1;22777 -1;22864 -1;25672 -1;25712 -1;25883 -1;25939 -1;26186 -1;26252 -1;26868 -1;26946 -1;27532 -1;27587 -1;28337 -1;28403 -1;27838 -1;27904 -1;29028 -1;29071 -1;29126 -1;29192 -1;29258 -1;29336 -1;29402 -1;29480 -1;29558 -1;29649 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05334 R002.0936;18139 R003.0997;18325 R002.0945;22126 R003.0973;22301 R002.0946;19074 R003.0987;19244 R002.0947;22777 R003.0974;22864 R002.0948;25672 R003.1009;25712 R002.0949;25883 R003.0975;25939 R002.0950;26186 R003.0988;26252 R002.0951;26868 R003.0976;26946 R002.0952;27532 R003.0998;27587 R003.0961;28337 R003.0981;28403 R003.0962;27838 R003.0991;27904 R003.0963;29028 R003.0982;29071 R003.0964;29126 R003.0996;29192 R003.0965;29258 R003.0983;29336 R003.0966;29402 R003.0992;29480 R003.0967;29558 R003.0984;29649 R003.0968"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05332 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-936277) 67108864, degreeTerms% "05332 1;05333 -1;21856 -1;24207 -1;22269 -1;24265 -1;24669 -1;24838 -1;25830 -1;26492 -1;26010 -1;26581 -1;26144 -1;26702 -1;28161 -1;28227 -1;28945 -1;28991 -1;27532 -1;27587 -1;28337 -1;28403 -1;27838 -1;27904 -1;29028 -1;29071 -1;29126 -1;29192 -1;29258 -1;29336 -1;29402 -1;29480 -1;29558 -1;29649 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05333 R002.0936;21856 R003.0999;24207 R002.0953;22269 R003.0977;24265 R003.1000;24669 R003.0989;24838 R002.0955;25830 R003.0978;26492 R003.1001;26010 R003.0995;26581 R002.0957;26144 R003.0979;26702 R002.0958;28161 R003.0990;28227 R002.0959;28945 R003.0980;28991 R003.0960;27532 R003.0998;27587 R003.0961;28337 R003.0981;28403 R003.0962;27838 R003.0991;27904 R003.0963;29028 R003.0982;29071 R003.0964;29126 R003.0996;29192 R003.0965;29258 R003.0983;29336 R003.0966;29402 R003.0992;29480 R003.0967;29558 R003.0984;29649 R003.0968"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01623 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-454599) 67108864, degreeTerms% "01623 1;01633 -1;04183 -1;05783 -1;04427 -1;06944 -1;05782 -1;08516 -1;06943 -1;09441 -1;07326 -1;10141 -1;07950 -1;10828 -1;10139 -1;11397 -1;10826 -1;11734 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01633 P002.0776;04183 P002.0782;04427 R003.1004;05782 P002.0784;06943 P002.0785;05783 P002.0786;06944 R003.1005;08516 P002.0788;09441 P002.0789;07326 P002.0790;07950 P002.0791;10139 P002.0792;10826 P002.0793;10141 P002.0794;10828 P002.0795;11397 P002.0796;11734 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01623 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-575831) 16777216, degreeTerms% "01623 1;01625 -1;05344 -1;05783 -1;06554 -1;06944 -1;08422 -1;08516 -1;09274 -1;09441 -1;09907 -1;10141 -1;10533 -1;10828 -1;11172 -1;11397 -1;11579 -1;11734 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01625 P002.0776;05344 P002.0816;05783 P002.0786;06554 P002.0800;06944 R003.1005;08422 P002.0808;08516 P002.0788;09274 P002.0801;09441 P002.0789;09907 P002.0812;10141 P002.0794;10533 P002.0804;10828 P002.0795;11172 P002.0810;11397 P002.0796;11579 P002.0805;11734 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01623 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-487823) 67108864, degreeTerms% "01623 1;01629 -1;04311 -1;04427 -1;06554 -1;06944 -1;06552 -1;06943 -1;09274 -1;09441 -1;07649 -1;07950 -1;10533 -1;10828 -1;10531 -1;10826 -1;11579 -1;11734 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01629 P002.0776;04311 P002.0798;04427 R003.1004;06552 P002.0799;06943 P002.0785;06554 P002.0800;06944 R003.1005;09274 P002.0801;09441 P002.0789;07649 P002.0802;07950 P002.0791;10531 P002.0803;10826 P002.0793;10533 P002.0804;10828 P002.0795;11579 P002.0805;11734 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01623 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3973585) 67108864, degreeTerms% "01623 1;01626 -1;05342 -1;05782 -1;08422 -1;08516 -1;06552 -1;06943 -1;09274 -1;09441 -1;09905 -1;10139 -1;11172 -1;11397 -1;10531 -1;10826 -1;11579 -1;11734 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01626 P002.0776;05342 P002.0807;05782 P002.0784;06552 P002.0799;06943 P002.0785;08422 P002.0808;08516 P002.0788;09274 P002.0801;09441 P002.0789;09905 P002.0809;10139 P002.0792;10531 P002.0803;10826 P002.0793;11172 P002.0810;11397 P002.0796;11579 P002.0805;11734 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01623 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-4747) 2097152, degreeTerms% "01623 1;01624 -1;07130 -1;07326 -1;09907 -1;10141 -1;07649 -1;07950 -1;10533 -1;10828 -1;09905 -1;10139 -1;11172 -1;11397 -1;10531 -1;10826 -1;11579 -1;11734 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01624 P002.0776;07130 P002.0811;07326 P002.0790;07649 P002.0802;07950 P002.0791;09905 P002.0809;10139 P002.0792;10531 P002.0803;10826 P002.0793;09907 P002.0812;10141 P002.0794;10533 P002.0804;10828 P002.0795;11172 P002.0810;11397 P002.0796;11579 P002.0805;11734 P002.0797"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05339 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (948201) 67108864, degreeTerms% "05339 1;05345 -1;16322 -1;16999 -1;17100 -1;18591 -1;18185 -1;18907 -1;22012 -1;22636 -1;18328 -1;22305 -1;19246 -1;22867 -1;25713 -1;25940 -1;26254 -1;26947 -1;24201 -1;24262 -1;24828 -1;26488 -1;26587 -1;26708 -1;28228 -1;28992 -1;27589 -1;28405 -1;27906 -1;29073 -1;29193 -1;29337 -1;29481 -1;29650 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05345 R002.0936;16322 R002.0937;16999 R002.0938;17100 R002.0939;18591 R002.0940;18185 R002.0941;18907 R002.0942;22012 R002.0943;22636 R002.0944;18328 R002.0945;22305 R002.0946;19246 R002.0947;22867 R002.0948;25713 R002.0949;25940 R002.0950;26254 R002.0951;26947 R002.0952;24201 R002.0953;24262 R002.0954;24828 R002.0955;26488 R002.0956;26587 R002.0957;26708 R002.0958;28228 R002.0959;28992 R003.0960;27589 R003.0961;28405 R003.0962;27906 R003.0963;29073 R003.0964;29193 R003.0965;29337 R003.0966;29481 R003.0967;29650 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05339 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2930897) 67108864, degreeTerms% "05339 1;05344 -1;16463 -1;16999 -1;18425 -1;18591 -1;18506 -1;18907 -1;22569 -1;22636 -1;22129 -1;22305 -1;22781 -1;22867 -1;25892 -1;25940 -1;26869 -1;26947 -1;22256 -1;24262 -1;25823 -1;26488 -1;26146 -1;26708 -1;28946 -1;28992 -1;28339 -1;28405 -1;29030 -1;29073 -1;29259 -1;29337 -1;29559 -1;29650 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05344 R002.0936;16463 R003.0969;16999 R002.0938;18425 R003.0970;18591 R002.0940;18506 R003.0971;18907 R002.0942;22569 R003.0972;22636 R002.0944;22129 R003.0973;22305 R002.0946;22781 R003.0974;22867 R002.0948;25892 R003.0975;25940 R002.0950;26869 R003.0976;26947 R002.0952;22256 R003.0977;24262 R002.0954;25823 R003.0978;26488 R002.0956;26146 R003.0979;26708 R002.0958;28946 R003.0980;28992 R003.0960;28339 R003.0981;28405 R003.0962;29030 R003.0982;29073 R003.0964;29259 R003.0983;29337 R003.0966;29559 R003.0984;29650 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05339 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (177835) 33554432, degreeTerms% "05339 1;05343 -1;16892 -1;17100 -1;18425 -1;18591 -1;21882 -1;22012 -1;22569 -1;22636 -1;19077 -1;19246 -1;22781 -1;22867 -1;26188 -1;26254 -1;26869 -1;26947 -1;24662 -1;24828 -1;25823 -1;26488 -1;28162 -1;28228 -1;28946 -1;28992 -1;27840 -1;27906 -1;29030 -1;29073 -1;29403 -1;29481 -1;29559 -1;29650 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05343 R002.0936;16892 R003.0985;17100 R002.0939;18425 R003.0970;18591 R002.0940;21882 R003.0986;22012 R002.0943;22569 R003.0972;22636 R002.0944;19077 R003.0987;19246 R002.0947;22781 R003.0974;22867 R002.0948;26188 R003.0988;26254 R002.0951;26869 R003.0976;26947 R002.0952;24662 R003.0989;24828 R002.0955;25823 R003.0978;26488 R002.0956;28162 R003.0990;28228 R002.0959;28946 R003.0980;28992 R003.0960;27840 R003.0991;27906 R003.0963;29030 R003.0982;29073 R003.0964;29403 R003.0992;29481 R003.0967;29559 R003.0984;29650 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05339 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1070553) 16777216, degreeTerms% "05339 1;05342 -1;17954 -1;18185 -1;18506 -1;18907 -1;21882 -1;22012 -1;22569 -1;22636 -1;25682 -1;25713 -1;25892 -1;25940 -1;26188 -1;26254 -1;26869 -1;26947 -1;26012 -1;26587 -1;26146 -1;26708 -1;28162 -1;28228 -1;28946 -1;28992 -1;29127 -1;29193 -1;29259 -1;29337 -1;29403 -1;29481 -1;29559 -1;29650 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05342 R002.0936;17954 R003.0993;18185 R002.0941;18506 R003.0971;18907 R002.0942;21882 R003.0986;22012 R002.0943;22569 R003.0972;22636 R002.0944;25682 R003.0994;25713 R002.0949;25892 R003.0975;25940 R002.0950;26188 R003.0988;26254 R002.0951;26869 R003.0976;26947 R002.0952;26012 R003.0995;26587 R002.0957;26146 R003.0979;26708 R002.0958;28162 R003.0990;28228 R002.0959;28946 R003.0980;28992 R003.0960;29127 R003.0996;29193 R003.0965;29259 R003.0983;29337 R003.0966;29403 R003.0992;29481 R003.0967;29559 R003.0984;29650 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05339 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1328729) 67108864, degreeTerms% "05339 1;05341 -1;18140 -1;18328 -1;22129 -1;22305 -1;19077 -1;19246 -1;22781 -1;22867 -1;25682 -1;25713 -1;25892 -1;25940 -1;26188 -1;26254 -1;26869 -1;26947 -1;27534 -1;27589 -1;28339 -1;28405 -1;27840 -1;27906 -1;29030 -1;29073 -1;29127 -1;29193 -1;29259 -1;29337 -1;29403 -1;29481 -1;29559 -1;29650 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05341 R002.0936;18140 R003.0997;18328 R002.0945;22129 R003.0973;22305 R002.0946;19077 R003.0987;19246 R002.0947;22781 R003.0974;22867 R002.0948;25682 R003.0994;25713 R002.0949;25892 R003.0975;25940 R002.0950;26188 R003.0988;26254 R002.0951;26869 R003.0976;26947 R002.0952;27534 R003.0998;27589 R003.0961;28339 R003.0981;28405 R003.0962;27840 R003.0991;27906 R003.0963;29030 R003.0982;29073 R003.0964;29127 R003.0996;29193 R003.0965;29259 R003.0983;29337 R003.0966;29403 R003.0992;29481 R003.0967;29559 R003.0984;29650 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05339 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-202729) 67108864, degreeTerms% "05339 1;05340 -1;21843 -1;24201 -1;22256 -1;24262 -1;24662 -1;24828 -1;25823 -1;26488 -1;26012 -1;26587 -1;26146 -1;26708 -1;28162 -1;28228 -1;28946 -1;28992 -1;27534 -1;27589 -1;28339 -1;28405 -1;27840 -1;27906 -1;29030 -1;29073 -1;29127 -1;29193 -1;29259 -1;29337 -1;29403 -1;29481 -1;29559 -1;29650 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05340 R002.0936;21843 R003.0999;24201 R002.0953;22256 R003.0977;24262 R002.0954;24662 R003.0989;24828 R002.0955;25823 R003.0978;26488 R002.0956;26012 R003.0995;26587 R002.0957;26146 R003.0979;26708 R002.0958;28162 R003.0990;28228 R002.0959;28946 R003.0980;28992 R003.0960;27534 R003.0998;27589 R003.0961;28339 R003.0981;28405 R003.0962;27840 R003.0991;27906 R003.0963;29030 R003.0982;29073 R003.0964;29127 R003.0996;29193 R003.0965;29259 R003.0983;29337 R003.0966;29403 R003.0992;29481 R003.0967;29559 R003.0984;29650 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01642 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-22215) 8388608, degreeTerms% "01642 1;01654 -1;04195 -1;05788 -1;04433 -1;06951 -1;05792 -1;08521 -1;06956 -1;09452 -1;07345 -1;10153 -1;07970 -1;10847 -1;10158 -1;11417 -1;10852 -1;11746 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01654 P002.0776;04195 P002.0782;04433 P002.0783;05788 P002.0784;06951 P002.0785;05792 P002.0786;06956 P002.0787;08521 P002.0788;09452 P002.0789;07345 P002.0790;07970 P002.0791;10153 P002.0792;10847 P002.0793;10158 P002.0794;10852 P002.0795;11417 P002.0796;11746 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01642 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-622657) 67108864, degreeTerms% "01642 1;01645 -1;05351 -1;05788 -1;06561 -1;06951 -1;08429 -1;08521 -1;09287 -1;09452 -1;09921 -1;10153 -1;10554 -1;10847 -1;11192 -1;11417 -1;11591 -1;11746 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01645 P002.0776;05351 P002.0807;05788 P002.0784;06561 P002.0799;06951 P002.0785;08429 P002.0808;08521 P002.0788;09287 P002.0801;09452 P002.0789;09921 P002.0809;10153 P002.0792;10554 P002.0803;10847 P002.0793;11192 P002.0810;11417 P002.0796;11591 P002.0805;11746 P002.0797"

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

end EN.Certificate.ReplayDegreeRows.Rows05536
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05552

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01642 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-955455) 33554432, degreeTerms% "01642 1;01649 -1;04305 -1;04433 -1;06561 -1;06951 -1;06573 -1;06956 -1;09287 -1;09452 -1;07667 -1;07970 -1;10554 -1;10847 -1;10559 -1;10852 -1;11591 -1;11746 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01649 P002.0776;04305 P002.0818;04433 P002.0783;06561 P002.0799;06951 P002.0785;06573 P002.0800;06956 P002.0787;09287 P002.0801;09452 P002.0789;07667 P002.0802;07970 P002.0791;10554 P002.0803;10847 P002.0793;10559 P002.0804;10852 P002.0795;11591 P002.0805;11746 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01642 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-4274537) 67108864, degreeTerms% "01642 1;01644 -1;05363 -1;05792 -1;08429 -1;08521 -1;06573 -1;06956 -1;09287 -1;09452 -1;09926 -1;10158 -1;11192 -1;11417 -1;10559 -1;10852 -1;11591 -1;11746 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01644 P002.0776;05363 P002.0816;05792 P002.0786;06573 P002.0800;06956 P002.0787;08429 P002.0808;08521 P002.0788;09287 P002.0801;09452 P002.0789;09926 P002.0812;10158 P002.0794;10559 P002.0804;10852 P002.0795;11192 P002.0810;11417 P002.0796;11591 P002.0805;11746 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01642 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1429005) 67108864, degreeTerms% "01642 1;01643 -1;07144 -1;07345 -1;09921 -1;10153 -1;07667 -1;07970 -1;10554 -1;10847 -1;09926 -1;10158 -1;11192 -1;11417 -1;10559 -1;10852 -1;11591 -1;11746 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01643 P002.0776;07144 P002.0811;07345 P002.0790;07667 P002.0802;07970 P002.0791;09921 P002.0809;10153 P002.0792;10554 P002.0803;10847 P002.0793;09926 P002.0812;10158 P002.0794;10559 P002.0804;10852 P002.0795;11192 P002.0810;11417 P002.0796;11591 P002.0805;11746 P002.0797"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05346 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-6016353) 67108864, degreeTerms% "05346 1;05352 -1;16324 -1;17000 -1;17101 -1;18592 -1;18186 -1;18908 -1;22013 -1;22637 -1;18329 -1;22306 -1;19247 -1;22868 -1;25714 -1;25942 -1;26258 -1;26952 -1;24186 -1;24248 -1;24830 -1;26471 -1;26557 -1;26678 -1;28232 -1;28994 -1;27592 -1;28409 -1;27910 -1;29075 -1;29194 -1;29338 -1;29482 -1;29651 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05352 R002.0936;16324 R002.0937;17000 R002.0938;17101 R002.0939;18592 R002.0940;18186 R002.0941;18908 R002.0942;22013 R002.0943;22637 R002.0944;18329 R002.0945;22306 R002.0946;19247 R002.0947;22868 R002.0948;25714 R002.0949;25942 R002.0950;26258 R002.0951;26952 R002.0952;24186 R002.0953;24248 R002.0954;24830 R002.0955;26471 R002.0956;26557 R002.0957;26678 R002.0958;28232 R002.0959;28994 R003.0960;27592 R003.0961;28409 R003.0962;27910 R003.0963;29075 R003.0964;29194 R003.0965;29338 R003.0966;29482 R003.0967;29651 R003.0968"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05346 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1285259) 67108864, degreeTerms% "05346 1;05351 -1;16448 -1;17000 -1;18416 -1;18592 -1;18481 -1;18908 -1;22558 -1;22637 -1;22130 -1;22306 -1;22782 -1;22868 -1;25894 -1;25942 -1;26874 -1;26952 -1;22238 -1;24248 -1;25797 -1;26471 -1;26128 -1;26678 -1;28948 -1;28994 -1;28343 -1;28409 -1;29032 -1;29075 -1;29260 -1;29338 -1;29560 -1;29651 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05351 R002.0936;16448 R003.0969;17000 R002.0938;18416 R003.1002;18592 R002.0940;18481 R003.0971;18908 R002.0942;22558 R003.1003;22637 R002.0944;22130 R003.0973;22306 R002.0946;22782 R003.0974;22868 R002.0948;25894 R003.0975;25942 R002.0950;26874 R003.0976;26952 R002.0952;22238 R003.0977;24248 R002.0954;25797 R003.0978;26471 R002.0956;26128 R003.0979;26678 R002.0958;28948 R003.0980;28994 R003.0960;28343 R003.0981;28409 R003.0962;29032 R003.0982;29075 R003.0964;29260 R003.0983;29338 R003.0966;29560 R003.0984;29651 R003.0968"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05346 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3025939) 67108864, degreeTerms% "05346 1;05350 -1;16885 -1;17101 -1;18416 -1;18592 -1;21883 -1;22013 -1;22558 -1;22637 -1;19078 -1;19247 -1;22782 -1;22868 -1;26192 -1;26258 -1;26874 -1;26952 -1;24658 -1;24830 -1;25797 -1;26471 -1;28166 -1;28232 -1;28948 -1;28994 -1;27844 -1;27910 -1;29032 -1;29075 -1;29404 -1;29482 -1;29560 -1;29651 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05350 R002.0936;16885 R003.1010;17101 R002.0939;18416 R003.1002;18592 R002.0940;21883 R003.0986;22013 R002.0943;22558 R003.1003;22637 R002.0944;19078 R003.0987;19247 R002.0947;22782 R003.0974;22868 R002.0948;26192 R003.0988;26258 R002.0951;26874 R003.0976;26952 R002.0952;24658 R003.1011;24830 R002.0955;25797 R003.0978;26471 R002.0956;28166 R003.0990;28232 R002.0959;28948 R003.0980;28994 R003.0960;27844 R003.0991;27910 R003.0963;29032 R003.0982;29075 R003.0964;29404 R003.0992;29482 R003.0967;29560 R003.0984;29651 R003.0968"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05346 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1430511) 16777216, degreeTerms% "05346 1;05349 -1;17955 -1;18186 -1;18481 -1;18908 -1;21883 -1;22013 -1;22558 -1;22637 -1;25683 -1;25714 -1;25894 -1;25942 -1;26192 -1;26258 -1;26874 -1;26952 -1;25994 -1;26557 -1;26128 -1;26678 -1;28166 -1;28232 -1;28948 -1;28994 -1;29128 -1;29194 -1;29260 -1;29338 -1;29404 -1;29482 -1;29560 -1;29651 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05349 R002.0936;17955 R003.0993;18186 R002.0941;18481 R003.0971;18908 R002.0942;21883 R003.0986;22013 R002.0943;22558 R003.1003;22637 R002.0944;25683 R003.0994;25714 R002.0949;25894 R003.0975;25942 R002.0950;26192 R003.0988;26258 R002.0951;26874 R003.0976;26952 R002.0952;25994 R003.0995;26557 R002.0957;26128 R003.0979;26678 R002.0958;28166 R003.0990;28232 R002.0959;28948 R003.0980;28994 R003.0960;29128 R003.0996;29194 R003.0965;29260 R003.0983;29338 R003.0966;29404 R003.0992;29482 R003.0967;29560 R003.0984;29651 R003.0968"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05346 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1668933) 16777216, degreeTerms% "05346 1;05348 -1;18143 -1;18329 -1;22130 -1;22306 -1;19078 -1;19247 -1;22782 -1;22868 -1;25683 -1;25714 -1;25894 -1;25942 -1;26192 -1;26258 -1;26874 -1;26952 -1;27537 -1;27592 -1;28343 -1;28409 -1;27844 -1;27910 -1;29032 -1;29075 -1;29128 -1;29194 -1;29260 -1;29338 -1;29404 -1;29482 -1;29560 -1;29651 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05348 R002.0936;18143 R003.0997;18329 R002.0945;22130 R003.0973;22306 R002.0946;19078 R003.0987;19247 R002.0947;22782 R003.0974;22868 R002.0948;25683 R003.0994;25714 R002.0949;25894 R003.0975;25942 R002.0950;26192 R003.0988;26258 R002.0951;26874 R003.0976;26952 R002.0952;27537 R003.0998;27592 R003.0961;28343 R003.0981;28409 R003.0962;27844 R003.0991;27910 R003.0963;29032 R003.0982;29075 R003.0964;29128 R003.0996;29194 R003.0965;29260 R003.0983;29338 R003.0966;29404 R003.0992;29482 R003.0967;29560 R003.0984;29651 R003.0968"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05346 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-547651) 8388608, degreeTerms% "05346 1;05347 -1;21832 -1;24186 -1;22238 -1;24248 -1;24658 -1;24830 -1;25797 -1;26471 -1;25994 -1;26557 -1;26128 -1;26678 -1;28166 -1;28232 -1;28948 -1;28994 -1;27537 -1;27592 -1;28343 -1;28409 -1;27844 -1;27910 -1;29032 -1;29075 -1;29128 -1;29194 -1;29260 -1;29338 -1;29404 -1;29482 -1;29560 -1;29651 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05347 R002.0936;21832 R003.0999;24186 R002.0953;22238 R003.0977;24248 R002.0954;24658 R003.1011;24830 R002.0955;25797 R003.0978;26471 R002.0956;25994 R003.0995;26557 R002.0957;26128 R003.0979;26678 R002.0958;28166 R003.0990;28232 R002.0959;28948 R003.0980;28994 R003.0960;27537 R003.0998;27592 R003.0961;28343 R003.0981;28409 R003.0962;27844 R003.0991;27910 R003.0963;29032 R003.0982;29075 R003.0964;29128 R003.0996;29194 R003.0965;29260 R003.0983;29338 R003.0966;29404 R003.0992;29482 R003.0967;29560 R003.0984;29651 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05353 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3767555) 33554432, degreeTerms% "05353 1;05359 -1;16325 -1;17002 -1;17103 -1;18594 -1;18187 -1;18909 -1;22014 -1;22638 -1;18331 -1;22309 -1;19249 -1;22871 -1;25715 -1;25943 -1;26260 -1;26953 -1;24192 -1;24254 -1;24833 -1;26478 -1;26565 -1;26686 -1;28233 -1;28995 -1;27594 -1;28411 -1;27912 -1;29077 -1;29195 -1;29339 -1;29483 -1;29652 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05359 R002.0936;16325 R002.0937;17002 R002.0938;17103 R002.0939;18594 R002.0940;18187 R002.0941;18909 R002.0942;22014 R002.0943;22638 R002.0944;18331 R002.0945;22309 R002.0946;19249 R002.0947;22871 R002.0948;25715 R002.0949;25943 R002.0950;26260 R002.0951;26953 R002.0952;24192 R002.0953;24254 R002.0954;24833 R002.0955;26478 R002.0956;26565 R002.0957;26686 R002.0958;28233 R002.0959;28995 R003.0960;27594 R003.0961;28411 R003.0962;27912 R003.0963;29077 R003.0964;29195 R003.0965;29339 R003.0966;29483 R003.0967;29652 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05353 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (78947) 4194304, degreeTerms% "05353 1;05358 -1;16454 -1;17002 -1;18426 -1;18594 -1;18494 -1;18909 -1;22570 -1;22638 -1;22132 -1;22309 -1;22786 -1;22871 -1;25895 -1;25943 -1;26875 -1;26953 -1;22251 -1;24254 -1;25812 -1;26478 -1;26135 -1;26686 -1;28949 -1;28995 -1;28345 -1;28411 -1;29034 -1;29077 -1;29261 -1;29339 -1;29561 -1;29652 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05358 R002.0936;16454 R003.0969;17002 R002.0938;18426 R003.0970;18594 R002.0940;18494 R003.0971;18909 R002.0942;22570 R003.0972;22638 R002.0944;22132 R003.0973;22309 R002.0946;22786 R003.0974;22871 R002.0948;25895 R003.0975;25943 R002.0950;26875 R003.0976;26953 R002.0952;22251 R003.0977;24254 R002.0954;25812 R003.0978;26478 R002.0956;26135 R003.0979;26686 R002.0958;28949 R003.0980;28995 R003.0960;28345 R003.0981;28411 R003.0962;29034 R003.0982;29077 R003.0964;29261 R003.0983;29339 R003.0966;29561 R003.0984;29652 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05353 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-456789) 67108864, degreeTerms% "05353 1;05357 -1;16894 -1;17103 -1;18426 -1;18594 -1;21884 -1;22014 -1;22570 -1;22638 -1;19081 -1;19249 -1;22786 -1;22871 -1;26194 -1;26260 -1;26875 -1;26953 -1;24666 -1;24833 -1;25812 -1;26478 -1;28167 -1;28233 -1;28949 -1;28995 -1;27846 -1;27912 -1;29034 -1;29077 -1;29405 -1;29483 -1;29561 -1;29652 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05357 R002.0936;16894 R003.0985;17103 R002.0939;18426 R003.0970;18594 R002.0940;21884 R003.0986;22014 R002.0943;22570 R003.0972;22638 R002.0944;19081 R003.0987;19249 R002.0947;22786 R003.0974;22871 R002.0948;26194 R003.0988;26260 R002.0951;26875 R003.0976;26953 R002.0952;24666 R003.0989;24833 R002.0955;25812 R003.0978;26478 R002.0956;28167 R003.0990;28233 R002.0959;28949 R003.0980;28995 R003.0960;27846 R003.0991;27912 R003.0963;29034 R003.0982;29077 R003.0964;29405 R003.0992;29483 R003.0967;29561 R003.0984;29652 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05353 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-734371) 67108864, degreeTerms% "05353 1;05356 -1;17956 -1;18187 -1;18494 -1;18909 -1;21884 -1;22014 -1;22570 -1;22638 -1;25684 -1;25715 -1;25895 -1;25943 -1;26194 -1;26260 -1;26875 -1;26953 -1;26001 -1;26565 -1;26135 -1;26686 -1;28167 -1;28233 -1;28949 -1;28995 -1;29129 -1;29195 -1;29261 -1;29339 -1;29405 -1;29483 -1;29561 -1;29652 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05356 R002.0936;17956 R003.0993;18187 R002.0941;18494 R003.0971;18909 R002.0942;21884 R003.0986;22014 R002.0943;22570 R003.0972;22638 R002.0944;25684 R003.0994;25715 R002.0949;25895 R003.0975;25943 R002.0950;26194 R003.0988;26260 R002.0951;26875 R003.0976;26953 R002.0952;26001 R003.0995;26565 R002.0957;26135 R003.0979;26686 R002.0958;28167 R003.0990;28233 R002.0959;28949 R003.0980;28995 R003.0960;29129 R003.0996;29195 R003.0965;29261 R003.0983;29339 R003.0966;29405 R003.0992;29483 R003.0967;29561 R003.0984;29652 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05353 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-8241247) 67108864, degreeTerms% "05353 1;05355 -1;18141 -1;18331 -1;22132 -1;22309 -1;19081 -1;19249 -1;22786 -1;22871 -1;25684 -1;25715 -1;25895 -1;25943 -1;26194 -1;26260 -1;26875 -1;26953 -1;27539 -1;27594 -1;28345 -1;28411 -1;27846 -1;27912 -1;29034 -1;29077 -1;29129 -1;29195 -1;29261 -1;29339 -1;29405 -1;29483 -1;29561 -1;29652 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05355 R002.0936;18141 R003.0997;18331 R002.0945;22132 R003.0973;22309 R002.0946;19081 R003.0987;19249 R002.0947;22786 R003.0974;22871 R002.0948;25684 R003.0994;25715 R002.0949;25895 R003.0975;25943 R002.0950;26194 R003.0988;26260 R002.0951;26875 R003.0976;26953 R002.0952;27539 R003.0998;27594 R003.0961;28345 R003.0981;28411 R003.0962;27846 R003.0991;27912 R003.0963;29034 R003.0982;29077 R003.0964;29129 R003.0996;29195 R003.0965;29261 R003.0983;29339 R003.0966;29405 R003.0992;29483 R003.0967;29561 R003.0984;29652 R003.0968"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05353 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1581175) 33554432, degreeTerms% "05353 1;05354 -1;21838 -1;24192 -1;22251 -1;24254 -1;24666 -1;24833 -1;25812 -1;26478 -1;26001 -1;26565 -1;26135 -1;26686 -1;28167 -1;28233 -1;28949 -1;28995 -1;27539 -1;27594 -1;28345 -1;28411 -1;27846 -1;27912 -1;29034 -1;29077 -1;29129 -1;29195 -1;29261 -1;29339 -1;29405 -1;29483 -1;29561 -1;29652 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05354 R002.0936;21838 R003.0999;24192 R002.0953;22251 R003.0977;24254 R002.0954;24666 R003.0989;24833 R002.0955;25812 R003.0978;26478 R002.0956;26001 R003.0995;26565 R002.0957;26135 R003.0979;26686 R002.0958;28167 R003.0990;28233 R002.0959;28949 R003.0980;28995 R003.0960;27539 R003.0998;27594 R003.0961;28345 R003.0981;28411 R003.0962;27846 R003.0991;27912 R003.0963;29034 R003.0982;29077 R003.0964;29129 R003.0996;29195 R003.0965;29261 R003.0983;29339 R003.0966;29405 R003.0992;29483 R003.0967;29561 R003.0984;29652 R003.0968"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01639 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1045977) 33554432, degreeTerms% "01639 1;01653 -1;04194 -1;05794 -1;04432 -1;06957 -1;05787 -1;08520 -1;06949 -1;09451 -1;07344 -1;10160 -1;07969 -1;10854 -1;10151 -1;11416 -1;10845 -1;11745 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01653 P002.0776;04194 P002.0782;04432 R003.1004;05787 P002.0784;06949 P002.0785;05794 P002.0786;06957 R003.1005;08520 P002.0788;09451 P002.0789;07344 P002.0790;07969 P002.0791;10151 P002.0792;10845 P002.0793;10160 P002.0794;10854 P002.0795;11416 P002.0796;11745 P002.0797"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05552
end
