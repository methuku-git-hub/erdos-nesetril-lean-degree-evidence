module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P005
public import ENReplay.DegreeTransfer.R000
public import ENReplay.DegreeTransfer.R002
public import ENReplay.DegreeTransfer.R003
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part002
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P009
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P015
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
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
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import ENReplay.Keys.P002
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05312

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02055 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-269335) 8388608, degreeTerms% "02055 1;02056 -1;08634 -1;09882 -1;12381 -1;12654 -1;09881 -1;11020 -1;12653 -1;13423 -1;12755 -1;13469 -1;12883 -1;13672 -1;13467 -1;13975 -1;13670 -1;14251 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02056 P003.0966;08634 P003.0997;12381 P003.0975;09881 P003.0987;12653 P003.0999;09882 P003.0993;12654 P003.0977;11020 P003.0988;13423 P003.1000;12755 P003.0996;12883 P003.0979;13467 P003.0989;13670 P003.0980;13469 P003.0994;13672 P003.0981;13975 P003.0990;14251 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01584 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-190625) 16777216, degreeTerms% "01584 1;01596 -1;04171 -1;05724 -1;04415 -1;06886 -1;05776 -1;08505 -1;06931 -1;09428 -1;07369 -1;10127 -1;08003 -1;10814 -1;10173 -1;11384 -1;10867 -1;11721 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01596 P002.0776;04171 P002.0782;04415 P002.0783;05724 P002.0823;06886 P002.0785;05776 P002.0824;06931 P002.0787;08505 P002.0815;09428 P002.0789;07369 P002.0790;08003 P002.0791;10127 P002.0792;10814 P002.0793;10173 P002.0825;10867 P002.0826;11384 P002.0796;11721 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01584 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-51667) 33554432, degreeTerms% "01584 1;01587 -1;05246 -1;05724 -1;06484 -1;06886 -1;08369 -1;08505 -1;09247 -1;09428 -1;09879 -1;10127 -1;10505 -1;10814 -1;11159 -1;11384 -1;11566 -1;11721 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01587 P002.0776;05246 P002.0807;05724 P002.0823;06484 P002.0799;06886 P002.0785;08369 P002.0808;08505 P002.0815;09247 P002.0801;09428 P002.0789;09879 P002.0809;10127 P002.0792;10505 P002.0803;10814 P002.0793;11159 P002.0810;11384 P002.0796;11566 P002.0805;11721 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01584 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-589759) 67108864, degreeTerms% "01584 1;01591 -1;04295 -1;04415 -1;06484 -1;06886 -1;06538 -1;06931 -1;09247 -1;09428 -1;07693 -1;08003 -1;10505 -1;10814 -1;10601 -1;10867 -1;11566 -1;11721 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01591 P002.0776;04295 P002.0798;04415 P002.0783;06484 P002.0799;06886 P002.0785;06538 P002.0800;06931 P002.0787;09247 P002.0801;09428 P002.0789;07693 P002.0802;08003 P002.0791;10505 P002.0803;10814 P002.0793;10601 P002.0804;10867 P002.0826;11566 P002.0805;11721 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01584 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-284385) 16777216, degreeTerms% "01584 1;01586 -1;05335 -1;05776 -1;08369 -1;08505 -1;06538 -1;06931 -1;09247 -1;09428 -1;09961 -1;10173 -1;11159 -1;11384 -1;10601 -1;10867 -1;11566 -1;11721 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01586 P002.0776;05335 P002.0816;05776 P002.0824;06538 P002.0800;06931 P002.0787;08369 P002.0808;08505 P002.0815;09247 P002.0801;09428 P002.0789;09961 P002.0812;10173 P002.0825;10601 P002.0804;10867 P002.0826;11159 P002.0810;11384 P002.0796;11566 P002.0805;11721 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01584 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1236649) 67108864, degreeTerms% "01584 1;01585 -1;07170 -1;07369 -1;09879 -1;10127 -1;07693 -1;08003 -1;10505 -1;10814 -1;09961 -1;10173 -1;11159 -1;11384 -1;10601 -1;10867 -1;11566 -1;11721 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01585 P002.0776;07170 P002.0811;07369 P002.0790;07693 P002.0802;08003 P002.0791;09879 P002.0809;10127 P002.0792;10505 P002.0803;10814 P002.0793;09961 P002.0812;10173 P002.0825;10601 P002.0804;10867 P002.0826;11159 P002.0810;11384 P002.0796;11566 P002.0805;11721 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05241 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-6307) 262144, degreeTerms% "05241 1;05247 -1;16308 -1;16974 -1;17090 -1;18562 -1;18160 -1;18890 -1;21993 -1;22616 -1;18311 -1;22285 -1;19236 -1;22855 -1;25700 -1;25926 -1;26243 -1;26925 -1;24176 -1;24238 -1;24815 -1;26460 -1;26543 -1;26654 -1;28208 -1;28973 -1;27579 -1;28394 -1;27895 -1;29063 -1;29179 -1;29323 -1;29467 -1;29636 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05247 R002.0936;16308 R002.0937;16974 R002.0938;17090 R002.0939;18562 R002.0940;18160 R002.0941;18890 R002.0942;21993 R002.0943;22616 R002.0944;18311 R002.0945;22285 R002.0946;19236 R002.0947;22855 R002.0948;25700 R002.0949;25926 R002.0950;26243 R002.0951;26925 R002.0952;24176 R002.0953;24238 R002.0954;24815 R002.0955;26460 R002.0956;26543 R002.0957;26654 R002.0958;28208 R002.0959;28973 R003.0960;27579 R003.0961;28394 R003.0962;27895 R003.0963;29063 R003.0964;29179 R003.0965;29323 R003.0966;29467 R003.0967;29636 R003.0968"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05241 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1075697) 67108864, degreeTerms% "05241 1;05246 -1;16438 -1;16974 -1;18407 -1;18562 -1;18468 -1;18890 -1;22548 -1;22616 -1;22119 -1;22285 -1;22767 -1;22855 -1;25870 -1;25926 -1;26847 -1;26925 -1;22227 -1;24238 -1;25784 -1;26460 -1;26108 -1;26654 -1;28927 -1;28973 -1;28328 -1;28394 -1;29020 -1;29063 -1;29245 -1;29323 -1;29545 -1;29636 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05246 R002.0936;16438 R003.0969;16974 R002.0938;18407 R003.1002;18562 R002.0940;18468 R003.0971;18890 R002.0942;22548 R003.1003;22616 R002.0944;22119 R003.0973;22285 R002.0946;22767 R003.0974;22855 R002.0948;25870 R003.0975;25926 R002.0950;26847 R003.0976;26925 R002.0952;22227 R003.0977;24238 R002.0954;25784 R003.0978;26460 R002.0956;26108 R003.0979;26654 R002.0958;28927 R003.0980;28973 R003.0960;28328 R003.0981;28394 R003.0962;29020 R003.0982;29063 R003.0964;29245 R003.0983;29323 R003.0966;29545 R003.0984;29636 R003.0968"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05241 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-24081) 4194304, degreeTerms% "05241 1;05245 -1;16883 -1;17090 -1;18407 -1;18562 -1;21862 -1;21993 -1;22548 -1;22616 -1;19065 -1;19236 -1;22767 -1;22855 -1;26177 -1;26243 -1;26847 -1;26925 -1;24657 -1;24815 -1;25784 -1;26460 -1;28142 -1;28208 -1;28927 -1;28973 -1;27829 -1;27895 -1;29020 -1;29063 -1;29389 -1;29467 -1;29545 -1;29636 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05245 R002.0936;16883 R003.0985;17090 R002.0939;18407 R003.1002;18562 R002.0940;21862 R003.0986;21993 R002.0943;22548 R003.1003;22616 R002.0944;19065 R003.0987;19236 R002.0947;22767 R003.0974;22855 R002.0948;26177 R003.0988;26243 R002.0951;26847 R003.0976;26925 R002.0952;24657 R003.0989;24815 R002.0955;25784 R003.0978;26460 R002.0956;28142 R003.0990;28208 R002.0959;28927 R003.0980;28973 R003.0960;27829 R003.0991;27895 R003.0963;29020 R003.0982;29063 R003.0964;29389 R003.0992;29467 R003.0967;29545 R003.0984;29636 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05241 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-317619) 67108864, degreeTerms% "05241 1;05244 -1;17946 -1;18160 -1;18468 -1;18890 -1;21862 -1;21993 -1;22548 -1;22616 -1;25672 -1;25700 -1;25870 -1;25926 -1;26177 -1;26243 -1;26847 -1;26925 -1;25983 -1;26543 -1;26108 -1;26654 -1;28142 -1;28208 -1;28927 -1;28973 -1;29113 -1;29179 -1;29245 -1;29323 -1;29389 -1;29467 -1;29545 -1;29636 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05244 R002.0936;17946 R003.0993;18160 R002.0941;18468 R003.0971;18890 R002.0942;21862 R003.0986;21993 R002.0943;22548 R003.1003;22616 R002.0944;25672 R003.0994;25700 R002.0949;25870 R003.0975;25926 R002.0950;26177 R003.0988;26243 R002.0951;26847 R003.0976;26925 R002.0952;25983 R003.0995;26543 R002.0957;26108 R003.0979;26654 R002.0958;28142 R003.0990;28208 R002.0959;28927 R003.0980;28973 R003.0960;29113 R003.0996;29179 R003.0965;29245 R003.0983;29323 R003.0966;29389 R003.0992;29467 R003.0967;29545 R003.0984;29636 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05241 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1072625) 16777216, degreeTerms% "05241 1;05243 -1;18132 -1;18311 -1;22119 -1;22285 -1;19065 -1;19236 -1;22767 -1;22855 -1;25672 -1;25700 -1;25870 -1;25926 -1;26177 -1;26243 -1;26847 -1;26925 -1;27524 -1;27579 -1;28328 -1;28394 -1;27829 -1;27895 -1;29020 -1;29063 -1;29113 -1;29179 -1;29245 -1;29323 -1;29389 -1;29467 -1;29545 -1;29636 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05243 R002.0936;18132 R003.0997;18311 R002.0945;22119 R003.0973;22285 R002.0946;19065 R003.0987;19236 R002.0947;22767 R003.0974;22855 R002.0948;25672 R003.0994;25700 R002.0949;25870 R003.0975;25926 R002.0950;26177 R003.0988;26243 R002.0951;26847 R003.0976;26925 R002.0952;27524 R003.0998;27579 R003.0961;28328 R003.0981;28394 R003.0962;27829 R003.0991;27895 R003.0963;29020 R003.0982;29063 R003.0964;29113 R003.0996;29179 R003.0965;29245 R003.0983;29323 R003.0966;29389 R003.0992;29467 R003.0967;29545 R003.0984;29636 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05241 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1070643) 67108864, degreeTerms% "05241 1;05242 -1;21823 -1;24176 -1;22227 -1;24238 -1;24657 -1;24815 -1;25784 -1;26460 -1;25983 -1;26543 -1;26108 -1;26654 -1;28142 -1;28208 -1;28927 -1;28973 -1;27524 -1;27579 -1;28328 -1;28394 -1;27829 -1;27895 -1;29020 -1;29063 -1;29113 -1;29179 -1;29245 -1;29323 -1;29389 -1;29467 -1;29545 -1;29636 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05242 R002.0936;21823 R003.0999;24176 R002.0953;22227 R003.0977;24238 R002.0954;24657 R003.0989;24815 R002.0955;25784 R003.0978;26460 R002.0956;25983 R003.0995;26543 R002.0957;26108 R003.0979;26654 R002.0958;28142 R003.0990;28208 R002.0959;28927 R003.0980;28973 R003.0960;27524 R003.0998;27579 R003.0961;28328 R003.0981;28394 R003.0962;27829 R003.0991;27895 R003.0963;29020 R003.0982;29063 R003.0964;29113 R003.0996;29179 R003.0965;29245 R003.0983;29323 R003.0966;29389 R003.0992;29467 R003.0967;29545 R003.0984;29636 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02075 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (25449) 67108864, degreeTerms% "02075 1;02079 -1;05254 -1;06429 -1;07527 -1;08933 -1;08675 -1;09195 -1;12034 -1;12153 -1;09896 -1;12661 -1;11039 -1;13430 -1;13476 -1;13679 -1;13982 -1;14258 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02079 P003.0966;05254 P003.0983;06429 P003.0968;07527 P003.0984;08933 P003.0970;08675 P003.0985;09195 P003.0972;12034 P003.0986;12153 P003.0974;09896 P003.0987;12661 P003.0999;11039 P003.0988;13430 P003.1000;13476 P003.0989;13679 P003.0980;13982 P003.0990;14258 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02075 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-228089) 67108864, degreeTerms% "02075 1;02084 -1;04576 -1;06429 -1;06477 -1;08933 -1;06679 -1;09195 -1;09233 -1;12153 -1;12345 -1;12661 -1;12681 -1;13430 -1;12890 -1;13679 -1;13731 -1;14258 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02084 P003.0966;04576 P003.0967;06429 P003.0968;06477 P003.0969;08933 P003.0970;06679 P003.0971;09195 P003.0972;09233 P003.0973;12153 P003.0974;12345 P003.0975;12661 P003.0999;12681 P003.0977;13430 P003.1000;12890 P003.0979;13679 P003.0980;13731 P003.0981;14258 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02075 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-34103) 16777216, degreeTerms% "02075 1;02078 -1;05378 -1;07527 -1;06477 -1;08933 -1;08722 -1;12034 -1;09233 -1;12153 -1;10000 -1;11039 -1;12681 -1;13430 -1;13528 -1;13982 -1;13731 -1;14258 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02078 P003.0966;05378 P003.0991;06477 P003.0969;07527 P003.0984;08933 P003.0970;08722 P003.0992;09233 P003.0973;12034 P003.0986;12153 P003.0974;10000 P003.0993;12681 P003.0977;11039 P003.0988;13430 P003.1000;13528 P003.0994;13731 P003.0981;13982 P003.0990;14258 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02075 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (191481) 67108864, degreeTerms% "02075 1;02077 -1;05838 -1;08675 -1;06679 -1;09195 -1;08722 -1;12034 -1;09233 -1;12153 -1;12762 -1;13476 -1;12890 -1;13679 -1;13528 -1;13982 -1;13731 -1;14258 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02077 P003.0966;05838 P003.0995;06679 P003.0971;08675 P003.0985;09195 P003.0972;08722 P003.0992;09233 P003.0973;12034 P003.0986;12153 P003.0974;12762 P003.0996;12890 P003.0979;13476 P003.0989;13679 P003.0980;13528 P003.0994;13731 P003.0981;13982 P003.0990;14258 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows05312
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05328

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02075 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-466267) 16777216, degreeTerms% "02075 1;02076 -1;08561 -1;09896 -1;12345 -1;12661 -1;10000 -1;11039 -1;12681 -1;13430 -1;12762 -1;13476 -1;12890 -1;13679 -1;13528 -1;13982 -1;13731 -1;14258 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02076 P003.0966;08561 P003.0997;12345 P003.0975;09896 P003.0987;12661 P003.0999;10000 P003.0993;12681 P003.0977;11039 P003.0988;13430 P003.1000;12762 P003.0996;12890 P003.0979;13476 P003.0989;13679 P003.0980;13528 P003.0994;13731 P003.0981;13982 P003.0990;14258 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05248 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1629621) 33554432, degreeTerms% "05248 1;05254 -1;16309 -1;16976 -1;17092 -1;18564 -1;18161 -1;18891 -1;21994 -1;22617 -1;18313 -1;22288 -1;19239 -1;22859 -1;25701 -1;25927 -1;26245 -1;26926 -1;24177 -1;24239 -1;24818 -1;26461 -1;26544 -1;26655 -1;28209 -1;28974 -1;27581 -1;28396 -1;27897 -1;29065 -1;29180 -1;29324 -1;29468 -1;29637 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05254 R002.0936;16309 R002.0937;16976 R002.0938;17092 R002.0939;18564 R002.0940;18161 R002.0941;18891 R002.0942;21994 R002.0943;22617 R002.0944;18313 R002.0945;22288 R002.0946;19239 R002.0947;22859 R002.0948;25701 R002.0949;25927 R002.0950;26245 R002.0951;26926 R002.0952;24177 R002.0953;24239 R002.0954;24818 R002.0955;26461 R002.0956;26544 R002.0957;26655 R002.0958;28209 R002.0959;28974 R003.0960;27581 R003.0961;28396 R003.0962;27897 R003.0963;29065 R003.0964;29180 R003.0965;29324 R003.0966;29468 R003.0967;29637 R003.0968"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05248 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1520917) 67108864, degreeTerms% "05248 1;05253 -1;16439 -1;16976 -1;18409 -1;18564 -1;18470 -1;18891 -1;22550 -1;22617 -1;22121 -1;22288 -1;22771 -1;22859 -1;25871 -1;25927 -1;26848 -1;26926 -1;22229 -1;24239 -1;25786 -1;26461 -1;26109 -1;26655 -1;28928 -1;28974 -1;28330 -1;28396 -1;29022 -1;29065 -1;29246 -1;29324 -1;29546 -1;29637 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05253 R002.0936;16439 R003.0969;16976 R002.0938;18409 R003.1002;18564 R002.0940;18470 R003.0971;18891 R002.0942;22550 R003.1003;22617 R002.0944;22121 R003.0973;22288 R002.0946;22771 R003.0974;22859 R002.0948;25871 R003.0975;25927 R002.0950;26848 R003.0976;26926 R002.0952;22229 R003.0977;24239 R002.0954;25786 R003.0978;26461 R002.0956;26109 R003.0979;26655 R002.0958;28928 R003.0980;28974 R003.0960;28330 R003.0981;28396 R003.0962;29022 R003.0982;29065 R003.0964;29246 R003.0983;29324 R003.0966;29546 R003.0984;29637 R003.0968"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05248 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1228423) 33554432, degreeTerms% "05248 1;05252 -1;16886 -1;17092 -1;18409 -1;18564 -1;21863 -1;21994 -1;22550 -1;22617 -1;19068 -1;19239 -1;22771 -1;22859 -1;26179 -1;26245 -1;26848 -1;26926 -1;24660 -1;24818 -1;25786 -1;26461 -1;28143 -1;28209 -1;28928 -1;28974 -1;27831 -1;27897 -1;29022 -1;29065 -1;29390 -1;29468 -1;29546 -1;29637 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05252 R002.0936;16886 R003.0985;17092 R002.0939;18409 R003.1002;18564 R002.0940;21863 R003.0986;21994 R002.0943;22550 R003.1003;22617 R002.0944;19068 R003.0987;19239 R002.0947;22771 R003.0974;22859 R002.0948;26179 R003.0988;26245 R002.0951;26848 R003.0976;26926 R002.0952;24660 R003.0989;24818 R002.0955;25786 R003.0978;26461 R002.0956;28143 R003.0990;28209 R002.0959;28928 R003.0980;28974 R003.0960;27831 R003.0991;27897 R003.0963;29022 R003.0982;29065 R003.0964;29390 R003.0992;29468 R003.0967;29546 R003.0984;29637 R003.0968"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05248 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1090339) 33554432, degreeTerms% "05248 1;05251 -1;17947 -1;18161 -1;18470 -1;18891 -1;21863 -1;21994 -1;22550 -1;22617 -1;25673 -1;25701 -1;25871 -1;25927 -1;26179 -1;26245 -1;26848 -1;26926 -1;25984 -1;26544 -1;26109 -1;26655 -1;28143 -1;28209 -1;28928 -1;28974 -1;29114 -1;29180 -1;29246 -1;29324 -1;29390 -1;29468 -1;29546 -1;29637 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05251 R002.0936;17947 R003.0993;18161 R002.0941;18470 R003.0971;18891 R002.0942;21863 R003.0986;21994 R002.0943;22550 R003.1003;22617 R002.0944;25673 R003.0994;25701 R002.0949;25871 R003.0975;25927 R002.0950;26179 R003.0988;26245 R002.0951;26848 R003.0976;26926 R002.0952;25984 R003.0995;26544 R002.0957;26109 R003.0979;26655 R002.0958;28143 R003.0990;28209 R002.0959;28928 R003.0980;28974 R003.0960;29114 R003.0996;29180 R003.0965;29246 R003.0983;29324 R003.0966;29390 R003.0992;29468 R003.0967;29546 R003.0984;29637 R003.0968"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05248 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-6450615) 67108864, degreeTerms% "05248 1;05250 -1;18130 -1;18313 -1;22121 -1;22288 -1;19068 -1;19239 -1;22771 -1;22859 -1;25673 -1;25701 -1;25871 -1;25927 -1;26179 -1;26245 -1;26848 -1;26926 -1;27526 -1;27581 -1;28330 -1;28396 -1;27831 -1;27897 -1;29022 -1;29065 -1;29114 -1;29180 -1;29246 -1;29324 -1;29390 -1;29468 -1;29546 -1;29637 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05250 R002.0936;18130 R003.0997;18313 R002.0945;22121 R003.0973;22288 R002.0946;19068 R003.0987;19239 R002.0947;22771 R003.0974;22859 R002.0948;25673 R003.0994;25701 R002.0949;25871 R003.0975;25927 R002.0950;26179 R003.0988;26245 R002.0951;26848 R003.0976;26926 R002.0952;27526 R003.0998;27581 R003.0961;28330 R003.0981;28396 R003.0962;27831 R003.0991;27897 R003.0963;29022 R003.0982;29065 R003.0964;29114 R003.0996;29180 R003.0965;29246 R003.0983;29324 R003.0966;29390 R003.0992;29468 R003.0967;29546 R003.0984;29637 R003.0968"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05248 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (3505) 8388608, degreeTerms% "05248 1;05249 -1;21824 -1;24177 -1;22229 -1;24239 -1;24660 -1;24818 -1;25786 -1;26461 -1;25984 -1;26544 -1;26109 -1;26655 -1;28143 -1;28209 -1;28928 -1;28974 -1;27526 -1;27581 -1;28330 -1;28396 -1;27831 -1;27897 -1;29022 -1;29065 -1;29114 -1;29180 -1;29246 -1;29324 -1;29390 -1;29468 -1;29546 -1;29637 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05249 R002.0936;21824 R003.0999;24177 R002.0953;22229 R003.0977;24239 R002.0954;24660 R003.0989;24818 R002.0955;25786 R003.0978;26461 R002.0956;25984 R003.0995;26544 R002.0957;26109 R003.0979;26655 R002.0958;28143 R003.0990;28209 R002.0959;28928 R003.0980;28974 R003.0960;27526 R003.0998;27581 R003.0961;28330 R003.0981;28396 R003.0962;27831 R003.0991;27897 R003.0963;29022 R003.0982;29065 R003.0964;29114 R003.0996;29180 R003.0965;29246 R003.0983;29324 R003.0966;29390 R003.0992;29468 R003.0967;29546 R003.0984;29637 R003.0968"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00665 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-586447) 67108864, degreeTerms% "00665 1;00671 -1;01617 -1;02922 -1;01828 -1;03440 -1;02975 -1;03601 -1;03433 -1;03754 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00671 P001.0478;01617 P002.0830;01828 P002.0769;02975 P002.0821;03433 P002.0771;02922 P002.0829;03440 P002.0831;03601 P002.0832;03754 P002.0775"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00665 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-561071) 33554432, degreeTerms% "00665 1;00666 -1;02147 -1;02922 -1;02971 -1;03440 -1;03172 -1;03601 -1;03590 -1;03754 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00666 P001.0478;02147 P002.0833;02971 P002.0820;02922 P002.0829;03440 P002.0831;03172 P002.0781;03590 P002.0813;03601 P002.0832;03754 P002.0775"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00665 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-356983) 67108864, degreeTerms% "00665 1;00675 -1;01611 -1;01828 -1;02971 -1;03440 -1;02911 -1;03433 -1;03590 -1;03754 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00675 P001.0478;01611 P002.0776;01828 P002.0769;02911 P002.0817;03433 P002.0771;02971 P002.0820;03440 P002.0831;03590 P002.0813;03754 P002.0775"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00665 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (433351) 33554432, degreeTerms% "00665 1;00668 -1;02136 -1;02975 -1;03172 -1;03601 -1;02911 -1;03433 -1;03590 -1;03754 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00668 P001.0478;02136 P002.0780;02911 P002.0817;02975 P002.0821;03433 P002.0771;03172 P002.0781;03590 P002.0813;03601 P002.0832;03754 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02138 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-4702843) 67108864, degreeTerms% "02138 1;02142 -1;05261 -1;06457 -1;07521 -1;08968 -1;08703 -1;09215 -1;12054 -1;12179 -1;09889 -1;12670 -1;11032 -1;13442 -1;13516 -1;13719 -1;14003 -1;14279 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02142 P003.0966;05261 P003.0983;06457 P003.0968;07521 P003.0984;08968 P003.0970;08703 P003.0985;09215 P003.0972;12054 P003.0986;12179 P003.0974;09889 P003.0987;12670 P003.0976;11032 P003.0988;13442 P003.0978;13516 P003.0989;13719 P003.0980;14003 P003.0990;14279 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02138 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1529365) 33554432, degreeTerms% "02138 1;02147 -1;04594 -1;06457 -1;06491 -1;08968 -1;06693 -1;09215 -1;09240 -1;12179 -1;12405 -1;12670 -1;12699 -1;13442 -1;12918 -1;13719 -1;13750 -1;14279 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02147 P003.0966;04594 P003.0967;06457 P003.0968;06491 P003.0969;08968 P003.0970;06693 P003.0971;09215 P003.0972;09240 P003.0973;12179 P003.0974;12405 P003.0975;12670 P003.0976;12699 P003.0977;13442 P003.0978;12918 P003.0979;13719 P003.0980;13750 P003.0981;14279 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02138 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3400217) 67108864, degreeTerms% "02138 1;02141 -1;05322 -1;07521 -1;06491 -1;08968 -1;08729 -1;12054 -1;09240 -1;12179 -1;09958 -1;11032 -1;12699 -1;13442 -1;13547 -1;14003 -1;13750 -1;14279 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02141 P003.0966;05322 P003.0991;06491 P003.0969;07521 P003.0984;08968 P003.0970;08729 P003.0992;09240 P003.0973;12054 P003.0986;12179 P003.0974;09958 P003.0993;12699 P003.0977;11032 P003.0988;13442 P003.0978;13547 P003.0994;13750 P003.0981;14003 P003.0990;14279 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02138 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3290301) 67108864, degreeTerms% "02138 1;02140 -1;05848 -1;08703 -1;06693 -1;09215 -1;08729 -1;12054 -1;09240 -1;12179 -1;12787 -1;13516 -1;12918 -1;13719 -1;13547 -1;14003 -1;13750 -1;14279 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02140 P003.0966;05848 R000.0302;06693 P003.0971;08703 P003.0985;09215 P003.0972;08729 P003.0992;09240 P003.0973;12054 P003.0986;12179 P003.0974;12787 P003.1005;12918 P003.0979;13516 P003.0989;13719 P003.0980;13547 P003.0994;13750 P003.0981;14003 P003.0990;14279 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (2, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02138 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3215793) 33554432, degreeTerms% "02138 1;02139 -1;08641 -1;09889 -1;12405 -1;12670 -1;09958 -1;11032 -1;12699 -1;13442 -1;12787 -1;13516 -1;12918 -1;13719 -1;13547 -1;14003 -1;13750 -1;14279 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02139 P003.0966;08641 P003.0997;12405 P003.0975;09889 P003.0987;12670 P003.0976;09958 P003.0993;12699 P003.0977;11032 P003.0988;13442 P003.0978;12787 P003.1005;12918 P003.0979;13516 P003.0989;13719 P003.0980;13547 P003.0994;13750 P003.0981;14003 P003.0990;14279 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows05328
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05344

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01605 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1735447) 33554432, degreeTerms% "01605 1;01617 -1;04177 -1;05738 -1;04422 -1;06900 -1;05762 -1;08512 -1;06924 -1;09435 -1;07375 -1;10134 -1;08010 -1;10821 -1;10166 -1;11391 -1;10860 -1;11728 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01617 P002.0776;04177 P002.0782;04422 P002.0783;05738 P002.0823;06900 P002.0785;05762 P002.0824;06924 P002.0787;08512 P002.0815;09435 P002.0789;07375 P002.0790;08010 P002.0791;10134 P002.0792;10821 P002.0793;10166 P002.0825;10860 P002.0826;11391 P002.0796;11728 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01605 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-5027461) 67108864, degreeTerms% "01605 1;01608 -1;05260 -1;05738 -1;06498 -1;06900 -1;08383 -1;08512 -1;09254 -1;09435 -1;09886 -1;10134 -1;10512 -1;10821 -1;11166 -1;11391 -1;11573 -1;11728 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01608 P002.0776;05260 P002.0807;05738 P002.0823;06498 P002.0799;06900 P002.0785;08383 P002.0808;08512 P002.0815;09254 P002.0801;09435 P002.0789;09886 P002.0809;10134 P002.0792;10512 P002.0803;10821 P002.0793;11166 P002.0810;11391 P002.0796;11573 P002.0805;11728 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01605 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-201917) 33554432, degreeTerms% "01605 1;01612 -1;04299 -1;04422 -1;06498 -1;06900 -1;06524 -1;06924 -1;09254 -1;09435 -1;07697 -1;08010 -1;10512 -1;10821 -1;10594 -1;10860 -1;11573 -1;11728 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01612 P002.0776;04299 P005.1849;04422 P002.0783;06498 P002.0799;06900 P002.0785;06524 P002.0800;06924 P002.0787;09254 P002.0801;09435 P002.0789;07697 P005.1850;08010 P002.0791;10512 P002.0803;10821 P002.0793;10594 P002.0804;10860 P002.0826;11573 P002.0805;11728 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01605 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-845889) 16777216, degreeTerms% "01605 1;01607 -1;05321 -1;05762 -1;08383 -1;08512 -1;06524 -1;06924 -1;09254 -1;09435 -1;09954 -1;10166 -1;11166 -1;11391 -1;10594 -1;10860 -1;11573 -1;11728 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01607 P002.0776;05321 P002.0816;05762 P002.0824;06524 P002.0800;06924 P002.0787;08383 P002.0808;08512 P002.0815;09254 P002.0801;09435 P002.0789;09954 P002.0812;10166 P002.0825;10594 P002.0804;10860 P002.0826;11166 P002.0810;11391 P002.0796;11573 P002.0805;11728 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01605 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-227153) 4194304, degreeTerms% "01605 1;01606 -1;07177 -1;07375 -1;09886 -1;10134 -1;07697 -1;08010 -1;10512 -1;10821 -1;09954 -1;10166 -1;11166 -1;11391 -1;10594 -1;10860 -1;11573 -1;11728 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01606 P002.0776;07177 P002.0811;07375 P002.0790;07697 P005.1850;08010 P002.0791;09886 P002.0809;10134 P002.0792;10512 P002.0803;10821 P002.0793;09954 P002.0812;10166 P002.0825;10594 P002.0804;10860 P002.0826;11166 P002.0810;11391 P002.0796;11573 P002.0805;11728 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05255 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1634371) 67108864, degreeTerms% "05255 1;05261 -1;16310 -1;16977 -1;17091 -1;18566 -1;18162 -1;18892 -1;21995 -1;22619 -1;18312 -1;22286 -1;19238 -1;22857 -1;25704 -1;25930 -1;26244 -1;26927 -1;24181 -1;24242 -1;24817 -1;26465 -1;26551 -1;26662 -1;28210 -1;28975 -1;27580 -1;28395 -1;27896 -1;29064 -1;29181 -1;29325 -1;29469 -1;29638 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05261 R002.0936;16310 R002.0937;16977 R002.0938;17091 R002.0939;18566 R002.0940;18162 R002.0941;18892 R002.0942;21995 R002.0943;22619 R002.0944;18312 R002.0945;22286 R002.0946;19238 R002.0947;22857 R002.0948;25704 R002.0949;25930 R002.0950;26244 R002.0951;26927 R002.0952;24181 R002.0953;24242 R002.0954;24817 R002.0955;26465 R002.0956;26551 R002.0957;26662 R002.0958;28210 R002.0959;28975 R003.0960;27580 R003.0961;28395 R003.0962;27896 R003.0963;29064 R003.0964;29181 R003.0965;29325 R003.0966;29469 R003.0967;29638 R003.0968"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05255 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-626631) 67108864, degreeTerms% "05255 1;05260 -1;16443 -1;16977 -1;18410 -1;18566 -1;18474 -1;18892 -1;22551 -1;22619 -1;22120 -1;22286 -1;22769 -1;22857 -1;25874 -1;25930 -1;26849 -1;26927 -1;22234 -1;24242 -1;25791 -1;26465 -1;26114 -1;26662 -1;28929 -1;28975 -1;28329 -1;28395 -1;29021 -1;29064 -1;29247 -1;29325 -1;29547 -1;29638 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05260 R002.0936;16443 R003.0969;16977 R002.0938;18410 R003.1002;18566 R002.0940;18474 R003.0971;18892 R002.0942;22551 R003.1003;22619 R002.0944;22120 R003.0973;22286 R002.0946;22769 R003.0974;22857 R002.0948;25874 R003.0975;25930 R002.0950;26849 R003.0976;26927 R002.0952;22234 R003.0977;24242 R002.0954;25791 R003.0978;26465 R002.0956;26114 R003.0979;26662 R002.0958;28929 R003.0980;28975 R003.0960;28329 R003.0981;28395 R003.0962;29021 R003.0982;29064 R003.0964;29247 R003.0983;29325 R003.0966;29547 R003.0984;29638 R003.0968"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05255 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2843775) 67108864, degreeTerms% "05255 1;05259 -1;16884 -1;17091 -1;18410 -1;18566 -1;21864 -1;21995 -1;22551 -1;22619 -1;19067 -1;19238 -1;22769 -1;22857 -1;26178 -1;26244 -1;26849 -1;26927 -1;24659 -1;24817 -1;25791 -1;26465 -1;28144 -1;28210 -1;28929 -1;28975 -1;27830 -1;27896 -1;29021 -1;29064 -1;29391 -1;29469 -1;29547 -1;29638 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05259 R002.0936;16884 R003.0985;17091 R002.0939;18410 R003.1002;18566 R002.0940;21864 R003.0986;21995 R002.0943;22551 R003.1003;22619 R002.0944;19067 R003.0987;19238 R002.0947;22769 R003.0974;22857 R002.0948;26178 R003.0988;26244 R002.0951;26849 R003.0976;26927 R002.0952;24659 R003.0989;24817 R002.0955;25791 R003.0978;26465 R002.0956;28144 R003.0990;28210 R002.0959;28929 R003.0980;28975 R003.0960;27830 R003.0991;27896 R003.0963;29021 R003.0982;29064 R003.0964;29391 R003.0992;29469 R003.0967;29547 R003.0984;29638 R003.0968"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05255 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1969093) 67108864, degreeTerms% "05255 1;05258 -1;17948 -1;18162 -1;18474 -1;18892 -1;21864 -1;21995 -1;22551 -1;22619 -1;25676 -1;25704 -1;25874 -1;25930 -1;26178 -1;26244 -1;26849 -1;26927 -1;25989 -1;26551 -1;26114 -1;26662 -1;28144 -1;28210 -1;28929 -1;28975 -1;29115 -1;29181 -1;29247 -1;29325 -1;29391 -1;29469 -1;29547 -1;29638 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05258 R002.0936;17948 R003.0993;18162 R002.0941;18474 R003.0971;18892 R002.0942;21864 R003.0986;21995 R002.0943;22551 R003.1003;22619 R002.0944;25676 R003.0994;25704 R002.0949;25874 R003.0975;25930 R002.0950;26178 R003.0988;26244 R002.0951;26849 R003.0976;26927 R002.0952;25989 R003.0995;26551 R002.0957;26114 R003.0979;26662 R002.0958;28144 R003.0990;28210 R002.0959;28929 R003.0980;28975 R003.0960;29115 R003.0996;29181 R003.0965;29247 R003.0983;29325 R003.0966;29391 R003.0992;29469 R003.0967;29547 R003.0984;29638 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05255 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3076689) 33554432, degreeTerms% "05255 1;05257 -1;18133 -1;18312 -1;22120 -1;22286 -1;19067 -1;19238 -1;22769 -1;22857 -1;25676 -1;25704 -1;25874 -1;25930 -1;26178 -1;26244 -1;26849 -1;26927 -1;27525 -1;27580 -1;28329 -1;28395 -1;27830 -1;27896 -1;29021 -1;29064 -1;29115 -1;29181 -1;29247 -1;29325 -1;29391 -1;29469 -1;29547 -1;29638 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05257 R002.0936;18133 R003.0997;18312 R002.0945;22120 R003.0973;22286 R002.0946;19067 R003.0987;19238 R002.0947;22769 R003.0974;22857 R002.0948;25676 R003.0994;25704 R002.0949;25874 R003.0975;25930 R002.0950;26178 R003.0988;26244 R002.0951;26849 R003.0976;26927 R002.0952;27525 R003.0998;27580 R003.0961;28329 R003.0981;28395 R003.0962;27830 R003.0991;27896 R003.0963;29021 R003.0982;29064 R003.0964;29115 R003.0996;29181 R003.0965;29247 R003.0983;29325 R003.0966;29391 R003.0992;29469 R003.0967;29547 R003.0984;29638 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05255 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-220993) 33554432, degreeTerms% "05255 1;05256 -1;21829 -1;24181 -1;22234 -1;24242 -1;24659 -1;24817 -1;25791 -1;26465 -1;25989 -1;26551 -1;26114 -1;26662 -1;28144 -1;28210 -1;28929 -1;28975 -1;27525 -1;27580 -1;28329 -1;28395 -1;27830 -1;27896 -1;29021 -1;29064 -1;29115 -1;29181 -1;29247 -1;29325 -1;29391 -1;29469 -1;29547 -1;29638 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05256 R002.0936;21829 R003.0999;24181 R002.0953;22234 R003.0977;24242 R002.0954;24659 R003.0989;24817 R002.0955;25791 R003.0978;26465 R002.0956;25989 R003.0995;26551 R002.0957;26114 R003.0979;26662 R002.0958;28144 R003.0990;28210 R002.0959;28929 R003.0980;28975 R003.0960;27525 R003.0998;27580 R003.0961;28329 R003.0981;28395 R003.0962;27830 R003.0991;27896 R003.0963;29021 R003.0982;29064 R003.0964;29115 R003.0996;29181 R003.0965;29247 R003.0983;29325 R003.0966;29391 R003.0992;29469 R003.0967;29547 R003.0984;29638 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00531 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-125693) 16777216, degreeTerms% "00531 1;00535 -1;01459 -1;02803 -1;01756 -1;03283 -1;02801 -1;03532 -1;03282 -1;03649 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00535 P001.0478;01459 P002.0768;01756 P002.0909;02801 P002.0770;03282 P002.0771;02803 P002.0772;03283 P003.1007;03532 P002.0774;03649 P002.0775"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00531 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-227617) 33554432, degreeTerms% "00531 1;00532 -1;02216 -1;02803 -1;02798 -1;03283 -1;03271 -1;03532 -1;03528 -1;03649 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00532 P001.0478;02216 P002.0814;02798 P002.0778;02803 P002.0772;03283 P003.1007;03271 P002.0781;03528 P002.0779;03532 P002.0774;03649 P002.0775"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00531 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-869617) 67108864, degreeTerms% "00531 1;00538 -1;01455 -1;01756 -1;02798 -1;03283 -1;02796 -1;03282 -1;03528 -1;03649 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00538 P001.0478;01455 P002.0776;01756 P002.0909;02796 P002.0777;03282 P002.0771;02798 P002.0778;03283 P003.1007;03528 P002.0779;03649 P002.0775"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 1), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00531 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-317097) 33554432, degreeTerms% "00531 1;00533 -1;02210 -1;02801 -1;03271 -1;03532 -1;02796 -1;03282 -1;03528 -1;03649 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00533 P001.0478;02210 P002.0780;02796 P002.0777;02801 P002.0770;03282 P002.0771;03271 P002.0781;03528 P002.0779;03532 P002.0774;03649 P002.0775"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02208 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-8361) 4194304, degreeTerms% "02208 1;02211 -1;05268 -1;06590 -1;07478 -1;09032 -1;08843 -1;09323 -1;12087 -1;12202 -1;09805 -1;12592 -1;10975 -1;13393 -1;13603 -1;13806 -1;14028 -1;14304 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02211 P003.0966;05268 P003.0991;06590 P003.0969;07478 P003.0984;09032 P003.0970;08843 P003.0992;09323 P003.0973;12087 P003.0986;12202 P003.0974;09805 P003.0993;12592 P003.1002;10975 P003.0988;13393 P003.0978;13603 P003.1011;13806 P003.1009;14028 P003.0990;14304 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05344
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05360

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02208 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-106627) 33554432, degreeTerms% "02208 1;02216 -1;04623 -1;06590 -1;06589 -1;09032 -1;06808 -1;09323 -1;09321 -1;12202 -1;12426 -1;12592 -1;12591 -1;13393 -1;13026 -1;13806 -1;13805 -1;14304 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02216 P003.0966;04623 P003.0967;06589 P003.0968;06590 P003.0969;09032 P003.0970;06808 P003.0971;09321 P003.0972;09323 P003.0973;12202 P003.0974;12426 P003.0975;12591 P003.0976;12592 P003.1002;13393 P003.0978;13026 P003.0979;13805 P003.1008;13806 P003.1009;14304 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02208 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-143097) 67108864, degreeTerms% "02208 1;02212 -1;05266 -1;07478 -1;06589 -1;09032 -1;08841 -1;12087 -1;09321 -1;12202 -1;09804 -1;10975 -1;12591 -1;13393 -1;13602 -1;14028 -1;13805 -1;14304 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02212 P003.0966;05266 P003.0983;06589 P003.0968;07478 P003.0984;09032 P003.0970;08841 P003.0985;09321 P003.0972;12087 P003.0986;12202 P003.0974;09804 P003.0987;12591 P003.0976;10975 P003.0988;13393 P003.0978;13602 P003.1010;13805 P003.1008;14028 P003.0990;14304 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02208 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-763469) 67108864, degreeTerms% "02208 1;02210 -1;05882 -1;08843 -1;06808 -1;09323 -1;08841 -1;12087 -1;09321 -1;12202 -1;12828 -1;13603 -1;13026 -1;13806 -1;13602 -1;14028 -1;13805 -1;14304 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02210 P003.0966;05882 P003.0995;06808 P003.0971;08841 P003.0985;09321 P003.0972;08843 P003.0992;09323 P003.0973;12087 P003.0986;12202 P003.0974;12828 P003.1003;13026 P003.0979;13602 P003.1010;13805 P003.1008;13603 P003.1011;13806 P003.1009;14028 P003.0990;14304 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02208 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1386209) 67108864, degreeTerms% "02208 1;02209 -1;08600 -1;09805 -1;12426 -1;12592 -1;09804 -1;10975 -1;12591 -1;13393 -1;12828 -1;13603 -1;13026 -1;13806 -1;13602 -1;14028 -1;13805 -1;14304 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02209 P003.0966;08600 P003.0997;12426 P003.0975;09804 P003.0987;12591 P003.0976;09805 P003.0993;12592 P003.1002;10975 P003.0988;13393 P003.0978;12828 P003.1003;13026 P003.0979;13602 P003.1010;13805 P003.1008;13603 P003.1011;13806 P003.1009;14028 P003.0990;14304 P003.0982"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01449 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-575637) 67108864, degreeTerms% "01449 1;01459 -1;04129 -1;05690 -1;04374 -1;06814 -1;05688 -1;08480 -1;06813 -1;09360 -1;07298 -1;10054 -1;07868 -1;10729 -1;10052 -1;11303 -1;10727 -1;11638 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01459 P002.0776;04129 P002.0782;04374 R003.1004;05688 P002.0784;06813 P002.0785;05690 P002.0786;06814 R003.1005;08480 P002.0788;09360 P002.0789;07298 P002.0790;07868 P002.0791;10052 P002.0792;10727 P002.0793;10054 P002.0794;10729 P002.0795;11303 P002.0796;11638 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01449 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (25739) 8388608, degreeTerms% "01449 1;01451 -1;05267 -1;05690 -1;06407 -1;06814 -1;08396 -1;08480 -1;09180 -1;09360 -1;09802 -1;10054 -1;10414 -1;10729 -1;11078 -1;11303 -1;11483 -1;11638 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01451 P002.0776;05267 P002.0816;05690 P002.0786;06407 P002.0800;06814 R003.1005;08396 P002.0808;08480 P002.0788;09180 P002.0801;09360 P002.0789;09802 P002.0812;10054 P002.0794;10414 P002.0804;10729 P002.0795;11078 P002.0810;11303 P002.0796;11483 P002.0805;11638 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01449 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-33489) 16777216, degreeTerms% "01449 1;01455 -1;04257 -1;04374 -1;06407 -1;06814 -1;06405 -1;06813 -1;09180 -1;09360 -1;07628 -1;07868 -1;10414 -1;10729 -1;10412 -1;10727 -1;11483 -1;11638 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01455 P002.0776;04257 P002.0798;04374 R003.1004;06405 P002.0799;06813 P002.0785;06407 P002.0800;06814 R003.1005;09180 P002.0801;09360 P002.0789;07628 P002.0802;07868 P002.0791;10412 P002.0803;10727 P002.0793;10414 P002.0804;10729 P002.0795;11483 P002.0805;11638 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01449 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-614983) 67108864, degreeTerms% "01449 1;01452 -1;05265 -1;05688 -1;08396 -1;08480 -1;06405 -1;06813 -1;09180 -1;09360 -1;09800 -1;10052 -1;11078 -1;11303 -1;10412 -1;10727 -1;11483 -1;11638 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01452 P002.0776;05265 P002.0807;05688 P002.0784;06405 P002.0799;06813 P002.0785;08396 P002.0808;08480 P002.0788;09180 P002.0801;09360 P002.0789;09800 P002.0809;10052 P002.0792;10412 P002.0803;10727 P002.0793;11078 P002.0810;11303 P002.0796;11483 P002.0805;11638 P002.0797"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 1), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01449 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (47539) 8388608, degreeTerms% "01449 1;01450 -1;07098 -1;07298 -1;09802 -1;10054 -1;07628 -1;07868 -1;10414 -1;10729 -1;09800 -1;10052 -1;11078 -1;11303 -1;10412 -1;10727 -1;11483 -1;11638 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01450 P002.0776;07098 P002.0811;07298 P002.0790;07628 P002.0802;07868 P002.0791;09800 P002.0809;10052 P002.0792;10412 P002.0803;10727 P002.0793;09802 P002.0812;10054 P002.0794;10414 P002.0804;10729 P002.0795;11078 P002.0810;11303 P002.0796;11483 P002.0805;11638 P002.0797"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05262 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-259327) 33554432, degreeTerms% "05262 1;05268 -1;16311 -1;16978 -1;17080 -1;18567 -1;18172 -1;18899 -1;21997 -1;22620 -1;18298 -1;22271 -1;19225 -1;22843 -1;25705 -1;25931 -1;26227 -1;26928 -1;24196 -1;24256 -1;24801 -1;26481 -1;26582 -1;26703 -1;28211 -1;28976 -1;27565 -1;28378 -1;27879 -1;29046 -1;29182 -1;29326 -1;29470 -1;29639 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05268 R002.0936;16311 R002.0937;16978 R002.0938;17080 R002.0939;18567 R002.0940;18172 R002.0941;18899 R002.0942;21997 R002.0943;22620 R002.0944;18298 R002.0945;22271 R002.0946;19225 R002.0947;22843 R002.0948;25705 R003.1006;25931 R003.1007;26227 R002.0951;26928 R002.0952;24196 R002.0953;24256 R002.0954;24801 R002.0955;26481 R002.0956;26582 R002.0957;26703 R002.0958;28211 R002.0959;28976 R003.0960;27565 R003.0961;28378 R003.0962;27879 R003.0963;29046 R003.0964;29182 R003.0965;29326 R003.0966;29470 R003.0967;29639 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05262 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-92125) 33554432, degreeTerms% "05262 1;05267 -1;16456 -1;16978 -1;18411 -1;18567 -1;18502 -1;18899 -1;22553 -1;22620 -1;22108 -1;22271 -1;22754 -1;22843 -1;25884 -1;25931 -1;26850 -1;26928 -1;22265 -1;24256 -1;25817 -1;26481 -1;26151 -1;26703 -1;28930 -1;28976 -1;28312 -1;28378 -1;29003 -1;29046 -1;29248 -1;29326 -1;29548 -1;29639 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05267 R002.0936;16456 R003.0969;16978 R002.0938;18411 R003.0970;18567 R002.0940;18502 R003.0971;18899 R002.0942;22553 R003.0972;22620 R002.0944;22108 R003.0973;22271 R002.0946;22754 R003.0974;22843 R002.0948;25884 R003.0975;25931 R003.1007;26850 R003.0976;26928 R002.0952;22265 R003.0977;24256 R002.0954;25817 R003.0978;26481 R002.0956;26151 R003.0979;26703 R002.0958;28930 R003.0980;28976 R003.0960;28312 R003.0981;28378 R003.0962;29003 R003.0982;29046 R003.0964;29248 R003.0983;29326 R003.0966;29548 R003.0984;29639 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05262 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (194431) 16777216, degreeTerms% "05262 1;05266 -1;16875 -1;17080 -1;18411 -1;18567 -1;21867 -1;21997 -1;22553 -1;22620 -1;19053 -1;19225 -1;22754 -1;22843 -1;26161 -1;26227 -1;26850 -1;26928 -1;24648 -1;24801 -1;25817 -1;26481 -1;28145 -1;28211 -1;28930 -1;28976 -1;27813 -1;27879 -1;29003 -1;29046 -1;29392 -1;29470 -1;29548 -1;29639 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05266 R002.0936;16875 R003.0985;17080 R002.0939;18411 R003.0970;18567 R002.0940;21867 R003.0986;21997 R002.0943;22553 R003.0972;22620 R002.0944;19053 R003.0987;19225 R002.0947;22754 R003.0974;22843 R002.0948;26161 R003.0988;26227 R002.0951;26850 R003.0976;26928 R002.0952;24648 R003.0989;24801 R002.0955;25817 R003.0978;26481 R002.0956;28145 R003.0990;28211 R002.0959;28930 R003.0980;28976 R003.0960;27813 R003.0991;27879 R003.0963;29003 R003.0982;29046 R003.0964;29392 R003.0992;29470 R003.0967;29548 R003.0984;29639 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05262 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-594319) 67108864, degreeTerms% "05262 1;05265 -1;17950 -1;18172 -1;18502 -1;18899 -1;21867 -1;21997 -1;22553 -1;22620 -1;25677 -1;25705 -1;25884 -1;25931 -1;26161 -1;26227 -1;26850 -1;26928 -1;26017 -1;26582 -1;26151 -1;26703 -1;28145 -1;28211 -1;28930 -1;28976 -1;29116 -1;29182 -1;29248 -1;29326 -1;29392 -1;29470 -1;29548 -1;29639 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05265 R002.0936;17950 R003.0993;18172 R002.0941;18502 R003.0971;18899 R002.0942;21867 R003.0986;21997 R002.0943;22553 R003.0972;22620 R002.0944;25677 R003.0994;25705 R003.1006;25884 R003.0975;25931 R003.1007;26161 R003.0988;26227 R002.0951;26850 R003.0976;26928 R002.0952;26017 R003.0995;26582 R002.0957;26151 R003.0979;26703 R002.0958;28145 R003.0990;28211 R002.0959;28930 R003.0980;28976 R003.0960;29116 R003.0996;29182 R003.0965;29248 R003.0983;29326 R003.0966;29392 R003.0992;29470 R003.0967;29548 R003.0984;29639 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05262 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-167551) 67108864, degreeTerms% "05262 1;05264 -1;18119 -1;18298 -1;22108 -1;22271 -1;19053 -1;19225 -1;22754 -1;22843 -1;25677 -1;25705 -1;25884 -1;25931 -1;26161 -1;26227 -1;26850 -1;26928 -1;27510 -1;27565 -1;28312 -1;28378 -1;27813 -1;27879 -1;29003 -1;29046 -1;29116 -1;29182 -1;29248 -1;29326 -1;29392 -1;29470 -1;29548 -1;29639 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05264 R002.0936;18119 R003.0997;18298 R002.0945;22108 R003.0973;22271 R002.0946;19053 R003.0987;19225 R002.0947;22754 R003.0974;22843 R002.0948;25677 R003.0994;25705 R003.1006;25884 R003.0975;25931 R003.1007;26161 R003.0988;26227 R002.0951;26850 R003.0976;26928 R002.0952;27510 R003.0998;27565 R003.0961;28312 R003.0981;28378 R003.0962;27813 R003.0991;27879 R003.0963;29003 R003.0982;29046 R003.0964;29116 R003.0996;29182 R003.0965;29248 R003.0983;29326 R003.0966;29392 R003.0992;29470 R003.0967;29548 R003.0984;29639 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05262 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-439931) 67108864, degreeTerms% "05262 1;05263 -1;21852 -1;24196 -1;22265 -1;24256 -1;24648 -1;24801 -1;25817 -1;26481 -1;26017 -1;26582 -1;26151 -1;26703 -1;28145 -1;28211 -1;28930 -1;28976 -1;27510 -1;27565 -1;28312 -1;28378 -1;27813 -1;27879 -1;29003 -1;29046 -1;29116 -1;29182 -1;29248 -1;29326 -1;29392 -1;29470 -1;29548 -1;29639 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05263 R002.0936;21852 R003.0999;24196 R002.0953;22265 R003.0977;24256 R002.0954;24648 R003.0989;24801 R002.0955;25817 R003.0978;26481 R002.0956;26017 R003.0995;26582 R002.0957;26151 R003.0979;26703 R002.0958;28145 R003.0990;28211 R002.0959;28930 R003.0980;28976 R003.0960;27510 R003.0998;27565 R003.0961;28312 R003.0981;28378 R003.0962;27813 R003.0991;27879 R003.0963;29003 R003.0982;29046 R003.0964;29116 R003.0996;29182 R003.0965;29248 R003.0983;29326 R003.0966;29392 R003.0992;29470 R003.0967;29548 R003.0984;29639 R003.0968"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00561 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (97487) 67108864, degreeTerms% "00561 1;00571 -1;01479 -1;02858 -1;01771 -1;03320 -1;02816 -1;03558 -1;03302 -1;03681 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00571 P001.0478;01479 P002.0776;01771 P002.0909;02816 P002.0777;03302 P002.0771;02858 P002.0778;03320 P003.1007;03558 P002.0779;03681 P002.0775"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05360
end
