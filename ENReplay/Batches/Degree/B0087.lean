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
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P002
public import ENReplay.Keys.P004
public import ENReplay.Keys.P005
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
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

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05568

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01639 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-9611539) 67108864, degreeTerms% "01639 1;01641 -1;05365 -1;05794 -1;06575 -1;06957 -1;08428 -1;08520 -1;09286 -1;09451 -1;09928 -1;10160 -1;10561 -1;10854 -1;11191 -1;11416 -1;11590 -1;11745 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01641 P002.0776;05365 P002.0816;05794 P002.0786;06575 P002.0800;06957 R003.1005;08428 P002.0808;08520 P002.0788;09286 P002.0801;09451 P002.0789;09928 P002.0812;10160 P002.0794;10561 P002.0804;10854 P002.0795;11191 P002.0810;11416 P002.0796;11590 P002.0805;11745 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01639 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-413373) 67108864, degreeTerms% "01639 1;01648 -1;04304 -1;04432 -1;06575 -1;06957 -1;06559 -1;06949 -1;09286 -1;09451 -1;07666 -1;07969 -1;10561 -1;10854 -1;10552 -1;10845 -1;11590 -1;11745 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01648 P002.0776;04304 P002.0818;04432 R003.1004;06559 P002.0799;06949 P002.0785;06575 P002.0800;06957 R003.1005;09286 P002.0801;09451 P002.0789;07666 P002.0802;07969 P002.0791;10552 P002.0803;10845 P002.0793;10561 P002.0804;10854 P002.0795;11590 P002.0805;11745 P002.0797"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01639 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-711701) 16777216, degreeTerms% "01639 1;01644 -1;05349 -1;05787 -1;08428 -1;08520 -1;06559 -1;06949 -1;09286 -1;09451 -1;09919 -1;10151 -1;11191 -1;11416 -1;10552 -1;10845 -1;11590 -1;11745 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01644 P002.0776;05349 P002.0807;05787 P002.0784;06559 P002.0799;06949 P002.0785;08428 P002.0808;08520 P002.0788;09286 P002.0801;09451 P002.0789;09919 P002.0809;10151 P002.0792;10552 P002.0803;10845 P002.0793;11191 P002.0810;11416 P002.0796;11590 P002.0805;11745 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01639 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1609873) 67108864, degreeTerms% "01639 1;01640 -1;07143 -1;07344 -1;09928 -1;10160 -1;07666 -1;07969 -1;10561 -1;10854 -1;09919 -1;10151 -1;11191 -1;11416 -1;10552 -1;10845 -1;11590 -1;11745 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01640 P002.0776;07143 P002.0811;07344 P002.0790;07666 P002.0802;07969 P002.0791;09919 P002.0809;10151 P002.0792;10552 P002.0803;10845 P002.0793;09928 P002.0812;10160 P002.0794;10561 P002.0804;10854 P002.0795;11191 P002.0810;11416 P002.0796;11590 P002.0805;11745 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05360 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-89895) 1048576, degreeTerms% "05360 1;05366 -1;16326 -1;17003 -1;17102 -1;18596 -1;18188 -1;18910 -1;22015 -1;22640 -1;18330 -1;22307 -1;19248 -1;22869 -1;25716 -1;25944 -1;26259 -1;26954 -1;24204 -1;24264 -1;24832 -1;26491 -1;26590 -1;26711 -1;28234 -1;28996 -1;27593 -1;28410 -1;27911 -1;29076 -1;29196 -1;29340 -1;29484 -1;29653 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05366 R002.0936;16326 R002.0937;17003 R002.0938;17102 R002.0939;18596 R002.0940;18188 R002.0941;18910 R002.0942;22015 R002.0943;22640 R002.0944;18330 R002.0945;22307 R002.0946;19248 R002.0947;22869 R002.0948;25716 R002.0949;25944 R002.0950;26259 R002.0951;26954 R002.0952;24204 R002.0953;24264 R002.0954;24832 R002.0955;26491 R002.0956;26590 R002.0957;26711 R002.0958;28234 R002.0959;28996 R003.0960;27593 R003.0961;28410 R003.0962;27911 R003.0963;29076 R003.0964;29196 R003.0965;29340 R003.0966;29484 R003.0967;29653 R003.0968"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05360 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-37079) 33554432, degreeTerms% "05360 1;05365 -1;16464 -1;17003 -1;18428 -1;18596 -1;18507 -1;18910 -1;22572 -1;22640 -1;22131 -1;22307 -1;22784 -1;22869 -1;25898 -1;25944 -1;26876 -1;26954 -1;22260 -1;24264 -1;25826 -1;26491 -1;26149 -1;26711 -1;28950 -1;28996 -1;28344 -1;28410 -1;29033 -1;29076 -1;29262 -1;29340 -1;29562 -1;29653 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05365 R002.0936;16464 R003.0969;17003 R002.0938;18428 R003.0970;18596 R002.0940;18507 R003.0971;18910 R002.0942;22572 R003.0972;22640 R002.0944;22131 R003.0973;22307 R002.0946;22784 R003.0974;22869 R002.0948;25898 R003.0975;25944 R002.0950;26876 R003.0976;26954 R002.0952;22260 R003.0977;24264 R002.0954;25826 R003.0978;26491 R002.0956;26149 R003.0979;26711 R002.0958;28950 R003.0980;28996 R003.0960;28344 R003.0981;28410 R003.0962;29033 R003.0982;29076 R003.0964;29262 R003.0983;29340 R003.0966;29562 R003.0984;29653 R003.0968"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05360 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1702215) 67108864, degreeTerms% "05360 1;05364 -1;16890 -1;17102 -1;18428 -1;18596 -1;21885 -1;22015 -1;22572 -1;22640 -1;19080 -1;19248 -1;22784 -1;22869 -1;26193 -1;26259 -1;26876 -1;26954 -1;24665 -1;24832 -1;25826 -1;26491 -1;28168 -1;28234 -1;28950 -1;28996 -1;27845 -1;27911 -1;29033 -1;29076 -1;29406 -1;29484 -1;29562 -1;29653 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05364 R002.0936;16890 R003.1010;17102 R002.0939;18428 R003.0970;18596 R002.0940;21885 R003.0986;22015 R002.0943;22572 R003.0972;22640 R002.0944;19080 R003.0987;19248 R002.0947;22784 R003.0974;22869 R002.0948;26193 R003.0988;26259 R002.0951;26876 R003.0976;26954 R002.0952;24665 R003.0989;24832 R002.0955;25826 R003.0978;26491 R002.0956;28168 R003.0990;28234 R002.0959;28950 R003.0980;28996 R003.0960;27845 R003.0991;27911 R003.0963;29033 R003.0982;29076 R003.0964;29406 R003.0992;29484 R003.0967;29562 R003.0984;29653 R003.0968"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05360 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-258017) 4194304, degreeTerms% "05360 1;05363 -1;17955 -1;18188 -1;18507 -1;18910 -1;21885 -1;22015 -1;22572 -1;22640 -1;25683 -1;25716 -1;25898 -1;25944 -1;26193 -1;26259 -1;26876 -1;26954 -1;26015 -1;26590 -1;26149 -1;26711 -1;28168 -1;28234 -1;28950 -1;28996 -1;29130 -1;29196 -1;29262 -1;29340 -1;29406 -1;29484 -1;29562 -1;29653 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05363 R002.0936;17955 R003.1008;18188 R002.0941;18507 R003.0971;18910 R002.0942;21885 R003.0986;22015 R002.0943;22572 R003.0972;22640 R002.0944;25683 R003.1009;25716 R002.0949;25898 R003.0975;25944 R002.0950;26193 R003.0988;26259 R002.0951;26876 R003.0976;26954 R002.0952;26015 R003.0995;26590 R002.0957;26149 R003.0979;26711 R002.0958;28168 R003.0990;28234 R002.0959;28950 R003.0980;28996 R003.0960;29130 R003.0996;29196 R003.0965;29262 R003.0983;29340 R003.0966;29406 R003.0992;29484 R003.0967;29562 R003.0984;29653 R003.0968"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05360 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-23047565) 67108864, degreeTerms% "05360 1;05362 -1;18144 -1;18330 -1;22131 -1;22307 -1;19080 -1;19248 -1;22784 -1;22869 -1;25683 -1;25716 -1;25898 -1;25944 -1;26193 -1;26259 -1;26876 -1;26954 -1;27538 -1;27593 -1;28344 -1;28410 -1;27845 -1;27911 -1;29033 -1;29076 -1;29130 -1;29196 -1;29262 -1;29340 -1;29406 -1;29484 -1;29562 -1;29653 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05362 R002.0936;18144 R003.0997;18330 R002.0945;22131 R003.0973;22307 R002.0946;19080 R003.0987;19248 R002.0947;22784 R003.0974;22869 R002.0948;25683 R003.1009;25716 R002.0949;25898 R003.0975;25944 R002.0950;26193 R003.0988;26259 R002.0951;26876 R003.0976;26954 R002.0952;27538 R003.0998;27593 R003.0961;28344 R003.0981;28410 R003.0962;27845 R003.0991;27911 R003.0963;29033 R003.0982;29076 R003.0964;29130 R003.0996;29196 R003.0965;29262 R003.0983;29340 R003.0966;29406 R003.0992;29484 R003.0967;29562 R003.0984;29653 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05360 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1470635) 33554432, degreeTerms% "05360 1;05361 -1;21847 -1;24204 -1;22260 -1;24264 -1;24665 -1;24832 -1;25826 -1;26491 -1;26015 -1;26590 -1;26149 -1;26711 -1;28168 -1;28234 -1;28950 -1;28996 -1;27538 -1;27593 -1;28344 -1;28410 -1;27845 -1;27911 -1;29033 -1;29076 -1;29130 -1;29196 -1;29262 -1;29340 -1;29406 -1;29484 -1;29562 -1;29653 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05361 R002.0936;21847 R003.0999;24204 R002.0953;22260 R003.0977;24264 R002.0954;24665 R003.0989;24832 R002.0955;25826 R003.0978;26491 R002.0956;26015 R003.0995;26590 R002.0957;26149 R003.0979;26711 R002.0958;28168 R003.0990;28234 R002.0959;28950 R003.0980;28996 R003.0960;27538 R003.0998;27593 R003.0961;28344 R003.0981;28410 R003.0962;27845 R003.0991;27911 R003.0963;29033 R003.0982;29076 R003.0964;29130 R003.0996;29196 R003.0965;29262 R003.0983;29340 R003.0966;29406 R003.0992;29484 R003.0967;29562 R003.0984;29653 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00588 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-480209) 67108864, degreeTerms% "00588 1;00593 -1;01675 -1;03032 -1;01784 -1;03348 -1;03071 -1;03614 -1;03472 -1;03710 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00593 P001.0478;01675 P002.0768;01784 P002.0769;03032 P002.0770;03348 P002.0771;03071 P002.0772;03472 P002.0773;03614 P002.0774;03710 P002.0834"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00588 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-107853) 67108864, degreeTerms% "00588 1;00590 -1;02046 -1;03032 -1;02798 -1;03348 -1;03106 -1;03614 -1;03528 -1;03710 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00590 P001.0478;02046 P002.0780;02798 P002.0817;03032 P002.0770;03348 P002.0771;03106 P002.0781;03528 P002.0835;03614 P002.0774;03710 P002.0834"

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

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00588 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-505969) 33554432, degreeTerms% "00588 1;00603 -1;01533 -1;01784 -1;02798 -1;03348 -1;02932 -1;03472 -1;03528 -1;03710 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00603 P001.0478;01533 P002.0776;01784 P002.0769;02798 P002.0817;03348 P002.0771;02932 P002.0820;03472 P002.0773;03528 P002.0835;03710 P002.0834"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00588 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-838661) 67108864, degreeTerms% "00588 1;00589 -1;02247 -1;03071 -1;03106 -1;03614 -1;02932 -1;03472 -1;03528 -1;03710 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00589 P001.0478;02247 P002.0814;02932 P002.0820;03071 P002.0772;03472 P002.0773;03106 P002.0781;03528 P002.0835;03614 P002.0774;03710 P002.0834"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02034 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (18567) 8388608, degreeTerms% "02034 1;02037 -1;05373 -1;06464 -1;07501 -1;08912 -1;08717 -1;09222 -1;12022 -1;12140 -1;09987 -1;12675 -1;11000 -1;13418 -1;13523 -1;13726 -1;13968 -1;14244 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02037 P003.0966;05373 P003.0991;06464 P003.0969;07501 P003.0984;08912 P003.0970;08717 P003.0992;09222 P003.0973;12022 P003.0986;12140 R003.1013;09987 P003.0993;12675 P003.0977;11000 P003.0988;13418 P003.1000;13523 P003.0994;13726 P003.0981;13968 P003.0990;14244 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02034 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (48021) 16777216, degreeTerms% "02034 1;02046 -1;04563 -1;06464 -1;06407 -1;08912 -1;06658 -1;09222 -1;09180 -1;12140 -1;12375 -1;12675 -1;12648 -1;13418 -1;12876 -1;13726 -1;13663 -1;14244 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02046 P003.0966;04563 P003.0967;06407 P003.0968;06464 P003.0969;08912 P003.0970;06658 P003.0971;09180 R003.1014;09222 P003.0973;12140 R003.1013;12375 P003.0975;12648 P003.0999;12675 P003.0977;13418 P003.1000;12876 P003.0979;13663 P003.0980;13726 P003.0981;14244 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05568
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05584

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02034 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (318851) 67108864, degreeTerms% "02034 1;02041 -1;05217 -1;07501 -1;06407 -1;08912 -1;08659 -1;12022 -1;09180 -1;12140 -1;09860 -1;11000 -1;12648 -1;13418 -1;13460 -1;13968 -1;13663 -1;14244 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02041 P003.0966;05217 P003.0983;06407 P003.0968;07501 P003.0984;08912 P003.0970;08659 P003.0985;09180 R003.1014;12022 P003.0986;12140 R003.1013;09860 P003.0987;12648 P003.0999;11000 P003.0988;13418 P003.1000;13460 P003.0989;13663 P003.0980;13968 P003.0990;14244 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02034 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-347215) 33554432, degreeTerms% "02034 1;02036 -1;05824 -1;08717 -1;06658 -1;09222 -1;08659 -1;12022 -1;09180 -1;12140 -1;12748 -1;13523 -1;12876 -1;13726 -1;13460 -1;13968 -1;13663 -1;14244 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02036 P003.0966;05824 P003.0995;06658 P003.0971;08659 P003.0985;09180 R003.1014;08717 P003.0992;09222 P003.0973;12022 P003.0986;12140 R003.1013;12748 P003.0996;12876 P003.0979;13460 P003.0989;13663 P003.0980;13523 P003.0994;13726 P003.0981;13968 P003.0990;14244 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02034 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-72847) 8388608, degreeTerms% "02034 1;02035 -1;08620 -1;09987 -1;12375 -1;12675 -1;09860 -1;11000 -1;12648 -1;13418 -1;12748 -1;13523 -1;12876 -1;13726 -1;13460 -1;13968 -1;13663 -1;14244 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02035 P003.0966;08620 P003.0997;12375 P003.0975;09860 P003.0987;12648 P003.0999;09987 P003.0993;12675 P003.0977;11000 P003.0988;13418 P003.1000;12748 P003.0996;12876 P003.0979;13460 P003.0989;13663 P003.0980;13523 P003.0994;13726 P003.0981;13968 P003.0990;14244 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01663 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-20501) 4194304, degreeTerms% "01663 1;01675 -1;04201 -1;05800 -1;04439 -1;06970 -1;05811 -1;08526 -1;06995 -1;09471 -1;07387 -1;10181 -1;08043 -1;10894 -1;10205 -1;11471 -1;10918 -1;11753 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01675 P002.0776;04201 P002.0782;04439 P002.0783;05800 P002.0784;06970 P002.0785;05811 P002.0786;06995 P002.0787;08526 P002.0788;09471 P002.0789;07387 P002.0790;08043 P002.0791;10181 P002.0792;10894 P002.0793;10205 P002.0794;10918 P002.0795;11471 P002.0796;11753 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01663 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (462959) 33554432, degreeTerms% "01663 1;01666 -1;05372 -1;05800 -1;06589 -1;06970 -1;08443 -1;08526 -1;09321 -1;09471 -1;09984 -1;10181 -1;10659 -1;10894 -1;11246 -1;11471 -1;11598 -1;11753 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01666 P002.0776;05372 P002.0807;05800 P002.0784;06589 P002.0799;06970 P002.0785;08443 P002.0808;08526 P002.0788;09321 P002.0801;09471 P002.0789;09984 P002.0809;10181 P002.0792;10659 P002.0803;10894 P002.0793;11246 P002.0810;11471 P002.0796;11598 P002.0805;11753 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01663 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-70063) 67108864, degreeTerms% "01663 1;01670 -1;04276 -1;04439 -1;06589 -1;06970 -1;06636 -1;06995 -1;09321 -1;09471 -1;07680 -1;08043 -1;10659 -1;10894 -1;10685 -1;10918 -1;11598 -1;11753 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01670 P002.0776;04276 P002.0818;04439 P002.0783;06589 P002.0799;06970 P002.0785;06636 P002.0800;06995 P002.0787;09321 P002.0801;09471 P002.0789;07680 P002.0819;08043 P002.0791;10659 P002.0803;10894 P002.0793;10685 P002.0804;10918 P002.0795;11598 P002.0805;11753 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01663 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-308635) 33554432, degreeTerms% "01663 1;01665 -1;05405 -1;05811 -1;08443 -1;08526 -1;06636 -1;06995 -1;09321 -1;09471 -1;10010 -1;10205 -1;11246 -1;11471 -1;10685 -1;10918 -1;11598 -1;11753 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01665 P002.0776;05405 P002.0816;05811 P002.0786;06636 P002.0800;06995 P002.0787;08443 P002.0808;08526 P002.0788;09321 P002.0801;09471 P002.0789;10010 P002.0812;10205 P002.0794;10685 P002.0804;10918 P002.0795;11246 P002.0810;11471 P002.0796;11598 P002.0805;11753 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01663 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (19665) 8388608, degreeTerms% "01663 1;01664 -1;07191 -1;07387 -1;09984 -1;10181 -1;07680 -1;08043 -1;10659 -1;10894 -1;10010 -1;10205 -1;11246 -1;11471 -1;10685 -1;10918 -1;11598 -1;11753 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01664 P002.0776;07191 P002.0811;07387 P002.0790;07680 P002.0819;08043 P002.0791;09984 P002.0809;10181 P002.0792;10659 P002.0803;10894 P002.0793;10010 P002.0812;10205 P002.0794;10685 P002.0804;10918 P002.0795;11246 P002.0810;11471 P002.0796;11598 P002.0805;11753 P002.0797"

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
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05367 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-412361) 67108864, degreeTerms% "05367 1;05373 -1;16327 -1;17004 -1;17104 -1;18597 -1;18190 -1;18911 -1;22017 -1;22641 -1;18333 -1;22311 -1;19250 -1;22872 -1;25717 -1;25949 -1;26276 -1;26977 -1;24183 -1;24243 -1;24841 -1;26466 -1;26552 -1;26673 -1;28250 -1;28997 -1;27604 -1;28427 -1;27928 -1;29078 -1;29197 -1;29341 -1;29485 -1;29654 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05373 R002.0936;16327 R002.0937;17004 R002.0938;17104 R002.0939;18597 R002.0940;18190 R002.0941;18911 R002.0942;22017 R002.0943;22641 R002.0944;18333 R002.0945;22311 R002.0946;19250 R002.0947;22872 R002.0948;25717 R002.0949;25949 R002.0950;26276 R002.0951;26977 R002.0952;24183 R002.0953;24243 R002.0954;24841 R002.0955;26466 R002.0956;26552 R002.0957;26673 R002.0958;28250 R002.0959;28997 R003.0960;27604 R003.0961;28427 R003.0962;27928 R003.0963;29078 R003.0964;29197 R003.0965;29341 R003.0966;29485 R003.0967;29654 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05367 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (107721) 16777216, degreeTerms% "05367 1;05372 -1;16444 -1;17004 -1;18411 -1;18597 -1;18476 -1;18911 -1;22553 -1;22641 -1;22134 -1;22311 -1;22788 -1;22872 -1;25905 -1;25949 -1;26899 -1;26977 -1;22235 -1;24243 -1;25793 -1;26466 -1;26125 -1;26673 -1;28951 -1;28997 -1;28361 -1;28427 -1;29035 -1;29078 -1;29263 -1;29341 -1;29563 -1;29654 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05372 R002.0936;16444 R003.0969;17004 R002.0938;18411 R003.1002;18597 R002.0940;18476 R003.0971;18911 R002.0942;22553 R003.1003;22641 R002.0944;22134 R003.0973;22311 R002.0946;22788 R003.0974;22872 R002.0948;25905 R003.0975;25949 R002.0950;26899 R003.0976;26977 R002.0952;22235 R003.0977;24243 R002.0954;25793 R003.0978;26466 R002.0956;26125 R003.0979;26673 R002.0958;28951 R003.0980;28997 R003.0960;28361 R003.0981;28427 R003.0962;29035 R003.0982;29078 R003.0964;29263 R003.0983;29341 R003.0966;29563 R003.0984;29654 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05367 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-553487) 67108864, degreeTerms% "05367 1;05371 -1;16880 -1;17104 -1;18411 -1;18597 -1;21888 -1;22017 -1;22553 -1;22641 -1;19083 -1;19250 -1;22788 -1;22872 -1;26210 -1;26276 -1;26899 -1;26977 -1;24654 -1;24841 -1;25793 -1;26466 -1;28184 -1;28250 -1;28951 -1;28997 -1;27862 -1;27928 -1;29035 -1;29078 -1;29407 -1;29485 -1;29563 -1;29654 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05371 R002.0936;16880 R003.1010;17104 R002.0939;18411 R003.1002;18597 R002.0940;21888 R003.0986;22017 R002.0943;22553 R003.1003;22641 R002.0944;19083 R003.0987;19250 R002.0947;22788 R003.0974;22872 R002.0948;26210 R003.0988;26276 R002.0951;26899 R003.0976;26977 R002.0952;24654 R003.1011;24841 R002.0955;25793 R003.0978;26466 R002.0956;28184 R003.0990;28250 R002.0959;28951 R003.0980;28997 R003.0960;27862 R003.0991;27928 R003.0963;29035 R003.0982;29078 R003.0964;29407 R003.0992;29485 R003.0967;29563 R003.0984;29654 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05367 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-24061) 33554432, degreeTerms% "05367 1;05370 -1;17957 -1;18190 -1;18476 -1;18911 -1;21888 -1;22017 -1;22553 -1;22641 -1;25686 -1;25717 -1;25905 -1;25949 -1;26210 -1;26276 -1;26899 -1;26977 -1;25991 -1;26552 -1;26125 -1;26673 -1;28184 -1;28250 -1;28951 -1;28997 -1;29131 -1;29197 -1;29263 -1;29341 -1;29407 -1;29485 -1;29563 -1;29654 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05370 R002.0936;17957 R003.0993;18190 R002.0941;18476 R003.0971;18911 R002.0942;21888 R003.0986;22017 R002.0943;22553 R003.1003;22641 R002.0944;25686 R003.0994;25717 R002.0949;25905 R003.0975;25949 R002.0950;26210 R003.0988;26276 R002.0951;26899 R003.0976;26977 R002.0952;25991 R003.0995;26552 R002.0957;26125 R003.0979;26673 R002.0958;28184 R003.0990;28250 R002.0959;28951 R003.0980;28997 R003.0960;29131 R003.0996;29197 R003.0965;29263 R003.0983;29341 R003.0966;29407 R003.0992;29485 R003.0967;29563 R003.0984;29654 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05367 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (14191) 4194304, degreeTerms% "05367 1;05369 -1;18152 -1;18333 -1;22134 -1;22311 -1;19083 -1;19250 -1;22788 -1;22872 -1;25686 -1;25717 -1;25905 -1;25949 -1;26210 -1;26276 -1;26899 -1;26977 -1;27549 -1;27604 -1;28361 -1;28427 -1;27862 -1;27928 -1;29035 -1;29078 -1;29131 -1;29197 -1;29263 -1;29341 -1;29407 -1;29485 -1;29563 -1;29654 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05369 R002.0936;18152 R003.0997;18333 R002.0945;22134 R003.0973;22311 R002.0946;19083 R003.0987;19250 R002.0947;22788 R003.0974;22872 R002.0948;25686 R003.0994;25717 R002.0949;25905 R003.0975;25949 R002.0950;26210 R003.0988;26276 R002.0951;26899 R003.0976;26977 R002.0952;27549 R003.0998;27604 R003.0961;28361 R003.0981;28427 R003.0962;27862 R003.0991;27928 R003.0963;29035 R003.0982;29078 R003.0964;29131 R003.0996;29197 R003.0965;29263 R003.0983;29341 R003.0966;29407 R003.0992;29485 R003.0967;29563 R003.0984;29654 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05367 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-276691) 67108864, degreeTerms% "05367 1;05368 -1;21830 -1;24183 -1;22235 -1;24243 -1;24654 -1;24841 -1;25793 -1;26466 -1;25991 -1;26552 -1;26125 -1;26673 -1;28184 -1;28250 -1;28951 -1;28997 -1;27549 -1;27604 -1;28361 -1;28427 -1;27862 -1;27928 -1;29035 -1;29078 -1;29131 -1;29197 -1;29263 -1;29341 -1;29407 -1;29485 -1;29563 -1;29654 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05368 R002.0936;21830 R003.0999;24183 R002.0953;22235 R003.0977;24243 R002.0954;24654 R003.1011;24841 R002.0955;25793 R003.0978;26466 R002.0956;25991 R003.0995;26552 R002.0957;26125 R003.0979;26673 R002.0958;28184 R003.0990;28250 R002.0959;28951 R003.0980;28997 R003.0960;27549 R003.0998;27604 R003.0961;28361 R003.0981;28427 R003.0962;27862 R003.0991;27928 R003.0963;29035 R003.0982;29078 R003.0964;29131 R003.0996;29197 R003.0965;29263 R003.0983;29341 R003.0966;29407 R003.0992;29485 R003.0967;29563 R003.0984;29654 R003.0968"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02071 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-337261) 67108864, degreeTerms% "02071 1;02074 -1;05380 -1;06478 -1;07526 -1;08932 -1;08724 -1;09235 -1;12033 -1;12152 -1;10001 -1;12682 -1;11038 -1;13429 -1;13530 -1;13733 -1;13981 -1;14257 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02074 P003.0966;05380 P003.0991;06478 P003.0969;07526 P003.0984;08932 P003.0970;08724 P003.0992;09235 P003.0973;12033 P003.0986;12152 R003.1013;10001 P003.0993;12682 P003.0977;11038 P003.0988;13429 P003.1000;13530 P003.0994;13733 P003.0981;13981 P003.0990;14257 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02071 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (64235) 16777216, degreeTerms% "02071 1;02083 -1;04575 -1;06478 -1;06428 -1;08932 -1;06678 -1;09235 -1;09193 -1;12152 -1;12344 -1;12682 -1;12660 -1;13429 -1;12889 -1;13733 -1;13677 -1;14257 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02083 P003.0966;04575 P003.0967;06428 P003.0968;06478 P003.0969;08932 P003.0970;06678 P003.0971;09193 R003.1014;09235 P003.0973;12152 R003.1013;12344 P003.0975;12660 P003.0999;12682 P003.0977;13429 P003.1000;12889 P003.0979;13677 P003.0980;13733 P003.0981;14257 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05584
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05600

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02071 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (534157) 67108864, degreeTerms% "02071 1;02078 -1;05252 -1;07526 -1;06428 -1;08932 -1;08673 -1;12033 -1;09193 -1;12152 -1;09895 -1;11038 -1;12660 -1;13429 -1;13474 -1;13981 -1;13677 -1;14257 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02078 P003.0966;05252 P003.0983;06428 P003.0968;07526 P003.0984;08932 P003.0970;08673 P003.0985;09193 R003.1014;12033 P003.0986;12152 R003.1013;09895 P003.0987;12660 P003.0999;11038 P003.0988;13429 P003.1000;13474 P003.0989;13677 P003.0980;13981 P003.0990;14257 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02071 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-54677) 2097152, degreeTerms% "02071 1;02073 -1;05837 -1;08724 -1;06678 -1;09235 -1;08673 -1;12033 -1;09193 -1;12152 -1;12761 -1;13530 -1;12889 -1;13733 -1;13474 -1;13981 -1;13677 -1;14257 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02073 P003.0966;05837 P003.0995;06678 P003.0971;08673 P003.0985;09193 R003.1014;08724 P003.0992;09235 P003.0973;12033 P003.0986;12152 R003.1013;12761 P003.0996;12889 P003.0979;13474 P003.0989;13677 P003.0980;13530 P003.0994;13733 P003.0981;13981 P003.0990;14257 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02071 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2114797) 67108864, degreeTerms% "02071 1;02072 -1;08560 -1;10001 -1;12344 -1;12682 -1;09895 -1;11038 -1;12660 -1;13429 -1;12761 -1;13530 -1;12889 -1;13733 -1;13474 -1;13981 -1;13677 -1;14257 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02072 P003.0966;08560 P003.0997;12344 P003.0975;09895 P003.0987;12660 P003.0999;10001 P003.0993;12682 P003.0977;11038 P003.0988;13429 P003.1000;12761 P003.0996;12889 P003.0979;13474 P003.0989;13677 P003.0980;13530 P003.0994;13733 P003.0981;13981 P003.0990;14257 P003.0982"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05374 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1397213) 67108864, degreeTerms% "05374 1;05380 -1;16328 -1;17006 -1;17106 -1;18599 -1;18191 -1;18913 -1;22018 -1;22643 -1;18335 -1;22314 -1;19253 -1;22876 -1;25718 -1;25950 -1;26278 -1;26978 -1;24184 -1;24245 -1;24844 -1;26468 -1;26553 -1;26674 -1;28251 -1;28998 -1;27606 -1;28429 -1;27930 -1;29079 -1;29198 -1;29342 -1;29486 -1;29655 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05380 R002.0936;16328 R002.0937;17006 R002.0938;17106 R002.0939;18599 R002.0940;18191 R002.0941;18913 R002.0942;22018 R002.0943;22643 R002.0944;18335 R002.0945;22314 R002.0946;19253 R002.0947;22876 R002.0948;25718 R002.0949;25950 R002.0950;26278 R002.0951;26978 R002.0952;24184 R002.0953;24245 R002.0954;24844 R002.0955;26468 R002.0956;26553 R002.0957;26674 R002.0958;28251 R002.0959;28998 R003.0960;27606 R003.0961;28429 R003.0962;27930 R003.0963;29079 R003.1015;29198 R003.0965;29342 R003.0966;29486 R003.0967;29655 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05374 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (213459) 16777216, degreeTerms% "05374 1;05379 -1;16445 -1;17006 -1;18413 -1;18599 -1;18478 -1;18913 -1;22555 -1;22643 -1;22136 -1;22314 -1;22792 -1;22876 -1;25906 -1;25950 -1;26900 -1;26978 -1;22237 -1;24245 -1;25795 -1;26468 -1;26126 -1;26674 -1;28952 -1;28998 -1;28363 -1;28429 -1;29036 -1;29079 -1;29264 -1;29342 -1;29564 -1;29655 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05379 R002.0936;16445 R003.0969;17006 R002.0938;18413 R003.1002;18599 R002.0940;18478 R003.0971;18913 R002.0942;22555 R003.1003;22643 R002.0944;22136 R003.0973;22314 R002.0946;22792 R003.0974;22876 R002.0948;25906 R003.0975;25950 R002.0950;26900 R003.0976;26978 R002.0952;22237 R003.0977;24245 R002.0954;25795 R003.0978;26468 R002.0956;26126 R003.0979;26674 R002.0958;28952 R003.0980;28998 R003.0960;28363 R003.0981;28429 R003.0962;29036 R003.1016;29079 R003.1015;29264 R003.0983;29342 R003.0966;29564 R003.0984;29655 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05374 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1096161) 67108864, degreeTerms% "05374 1;05378 -1;16886 -1;17106 -1;18413 -1;18599 -1;21889 -1;22018 -1;22555 -1;22643 -1;19086 -1;19253 -1;22792 -1;22876 -1;26212 -1;26278 -1;26900 -1;26978 -1;24660 -1;24844 -1;25795 -1;26468 -1;28185 -1;28251 -1;28952 -1;28998 -1;27864 -1;27930 -1;29036 -1;29079 -1;29408 -1;29486 -1;29564 -1;29655 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05378 R002.0936;16886 R003.1010;17106 R002.0939;18413 R003.1002;18599 R002.0940;21889 R003.0986;22018 R002.0943;22555 R003.1003;22643 R002.0944;19086 R003.0987;19253 R002.0947;22792 R003.0974;22876 R002.0948;26212 R003.0988;26278 R002.0951;26900 R003.0976;26978 R002.0952;24660 R003.1011;24844 R002.0955;25795 R003.0978;26468 R002.0956;28185 R003.0990;28251 R002.0959;28952 R003.0980;28998 R003.0960;27864 R003.0991;27930 R003.0963;29036 R003.1016;29079 R003.1015;29408 R003.0992;29486 R003.0967;29564 R003.0984;29655 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05374 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-531397) 33554432, degreeTerms% "05374 1;05377 -1;17958 -1;18191 -1;18478 -1;18913 -1;21889 -1;22018 -1;22555 -1;22643 -1;25687 -1;25718 -1;25906 -1;25950 -1;26212 -1;26278 -1;26900 -1;26978 -1;25992 -1;26553 -1;26126 -1;26674 -1;28185 -1;28251 -1;28952 -1;28998 -1;29132 -1;29198 -1;29264 -1;29342 -1;29408 -1;29486 -1;29564 -1;29655 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05377 R002.0936;17958 R003.0993;18191 R002.0941;18478 R003.0971;18913 R002.0942;21889 R003.0986;22018 R002.0943;22555 R003.1003;22643 R002.0944;25687 R003.0994;25718 R002.0949;25906 R003.0975;25950 R002.0950;26212 R003.0988;26278 R002.0951;26900 R003.0976;26978 R002.0952;25992 R003.0995;26553 R002.0957;26126 R003.0979;26674 R002.0958;28185 R003.0990;28251 R002.0959;28952 R003.0980;28998 R003.0960;29132 R003.0996;29198 R003.0965;29264 R003.0983;29342 R003.0966;29408 R003.0992;29486 R003.0967;29564 R003.0984;29655 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05374 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-929421) 33554432, degreeTerms% "05374 1;05376 -1;18147 -1;18335 -1;22136 -1;22314 -1;19086 -1;19253 -1;22792 -1;22876 -1;25687 -1;25718 -1;25906 -1;25950 -1;26212 -1;26278 -1;26900 -1;26978 -1;27551 -1;27606 -1;28363 -1;28429 -1;27864 -1;27930 -1;29036 -1;29079 -1;29132 -1;29198 -1;29264 -1;29342 -1;29408 -1;29486 -1;29564 -1;29655 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05376 R002.0936;18147 R003.0997;18335 R002.0945;22136 R003.0973;22314 R002.0946;19086 R003.0987;19253 R002.0947;22792 R003.0974;22876 R002.0948;25687 R003.0994;25718 R002.0949;25906 R003.0975;25950 R002.0950;26212 R003.0988;26278 R002.0951;26900 R003.0976;26978 R002.0952;27551 R003.0998;27606 R003.0961;28363 R003.0981;28429 R003.0962;27864 R003.0991;27930 R003.0963;29036 R003.1016;29079 R003.1015;29132 R003.0996;29198 R003.0965;29264 R003.0983;29342 R003.0966;29408 R003.0992;29486 R003.0967;29564 R003.0984;29655 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05374 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-496195) 16777216, degreeTerms% "05374 1;05375 -1;21831 -1;24184 -1;22237 -1;24245 -1;24660 -1;24844 -1;25795 -1;26468 -1;25992 -1;26553 -1;26126 -1;26674 -1;28185 -1;28251 -1;28952 -1;28998 -1;27551 -1;27606 -1;28363 -1;28429 -1;27864 -1;27930 -1;29036 -1;29079 -1;29132 -1;29198 -1;29264 -1;29342 -1;29408 -1;29486 -1;29564 -1;29655 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05375 R002.0936;21831 R003.0999;24184 R002.0953;22237 R003.0977;24245 R002.0954;24660 R003.1011;24844 R002.0955;25795 R003.0978;26468 R002.0956;25992 R003.0995;26553 R002.0957;26126 R003.0979;26674 R002.0958;28185 R003.0990;28251 R002.0959;28952 R003.0980;28998 R003.0960;27551 R003.0998;27606 R003.0961;28363 R003.0981;28429 R003.0962;27864 R003.0991;27930 R003.0963;29036 R003.1016;29079 R003.1015;29132 R003.0996;29198 R003.0965;29264 R003.0983;29342 R003.0966;29408 R003.0992;29486 R003.0967;29564 R003.0984;29655 R003.0968"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00617 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-386481) 33554432, degreeTerms% "00617 1;00621 -1;01691 -1;03052 -1;01800 -1;03385 -1;03050 -1;03628 -1;03383 -1;03723 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00621 P001.0478;01691 P002.0768;01800 P002.0769;03050 P002.0770;03383 P002.0771;03052 P002.0772;03385 P002.0773;03628 P002.0774;03723 P002.0834"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00617 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1061501) 67108864, degreeTerms% "00617 1;00618 -1;02125 -1;03052 -1;02832 -1;03385 -1;03159 -1;03628 -1;03541 -1;03723 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00618 P001.0478;02125 P002.0814;02832 P002.0820;03052 P002.0772;03385 P002.0773;03159 P002.0781;03541 P002.0835;03628 P002.0774;03723 P002.0834"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00617 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-974479) 67108864, degreeTerms% "00617 1;00628 -1;01550 -1;01800 -1;02832 -1;03385 -1;02827 -1;03383 -1;03541 -1;03723 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00628 P001.0478;01550 P002.0776;01800 P002.0769;02827 P002.0817;03383 P002.0771;02832 P002.0820;03385 P002.0773;03541 P002.0835;03723 P002.0834"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[0, 1, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00617 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1013223) 33554432, degreeTerms% "00617 1;00619 -1;02115 -1;03050 -1;03159 -1;03628 -1;02827 -1;03383 -1;03541 -1;03723 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00619 P001.0478;02115 P002.0780;02827 P002.0817;03050 P002.0770;03383 P002.0771;03159 P002.0781;03541 P002.0835;03628 P002.0774;03723 P002.0834"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02113 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (526461) 67108864, degreeTerms% "02113 1;02116 -1;05387 -1;06506 -1;07508 -1;08953 -1;08752 -1;09263 -1;12046 -1;12165 -1;09994 -1;12707 -1;11013 -1;13431 -1;13563 -1;13766 -1;13995 -1;14271 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02116 P003.0966;05387 P003.0991;06506 P003.0969;07508 P003.0984;08953 P003.0970;08752 P003.0992;09263 P003.0973;12046 P003.0986;12165 R003.1013;09994 P003.0993;12707 P003.0977;11013 P003.0988;13431 P003.0978;13563 P003.0994;13766 P003.0981;13995 P003.0990;14271 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02113 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-232357) 16777216, degreeTerms% "02113 1;02125 -1;04587 -1;06506 -1;06442 -1;08953 -1;06685 -1;09263 -1;09199 -1;12165 -1;12398 -1;12707 -1;12662 -1;13431 -1;12910 -1;13766 -1;13703 -1;14271 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02125 P003.0966;04587 P003.0967;06442 P003.0968;06506 P003.0969;08953 P003.0970;06685 P003.0971;09199 R003.1014;09263 P003.0973;12165 R003.1013;12398 P003.0975;12662 P003.0976;12707 P003.0977;13431 P003.0978;12910 P003.0979;13703 P003.0980;13766 P003.0981;14271 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02113 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-142169) 33554432, degreeTerms% "02113 1;02120 -1;05231 -1;07508 -1;06442 -1;08953 -1;08680 -1;12046 -1;09199 -1;12165 -1;09874 -1;11013 -1;12662 -1;13431 -1;13500 -1;13995 -1;13703 -1;14271 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02120 P003.0966;05231 P003.0983;06442 P003.0968;07508 P003.0984;08953 P003.0970;08680 P003.0985;09199 R003.1014;12046 P003.0986;12165 R003.1013;09874 P003.0987;12662 P003.0976;11013 P003.0988;13431 P003.0978;13500 P003.0989;13703 P003.0980;13995 P003.0990;14271 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05600
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05616

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02113 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2056387) 67108864, degreeTerms% "02113 1;02115 -1;05843 -1;08752 -1;06685 -1;09263 -1;08680 -1;12046 -1;09199 -1;12165 -1;12782 -1;13563 -1;12910 -1;13766 -1;13500 -1;13995 -1;13703 -1;14271 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02115 P003.0966;05843 P003.0995;06685 P003.0971;08680 P003.0985;09199 R003.1014;08752 P003.0992;09263 P003.0973;12046 P003.0986;12165 R003.1013;12782 P003.1003;12910 P003.0979;13500 P003.0989;13703 P003.0980;13563 P003.0994;13766 P003.0981;13995 P003.0990;14271 P003.0982"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02113 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (18637) 8388608, degreeTerms% "02113 1;02114 -1;08627 -1;09994 -1;12398 -1;12707 -1;09874 -1;11013 -1;12662 -1;13431 -1;12782 -1;13563 -1;12910 -1;13766 -1;13500 -1;13995 -1;13703 -1;14271 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02114 P003.0966;08627 P003.0997;12398 P003.0975;09874 P003.0987;12662 P003.0976;09994 P003.0993;12707 P003.0977;11013 P003.0988;13431 P003.0978;12782 P003.1003;12910 P003.0979;13500 P003.0989;13703 P003.0980;13563 P003.0994;13766 P003.0981;13995 P003.0990;14271 P003.0982"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01681 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-389061) 33554432, degreeTerms% "01681 1;01691 -1;04206 -1;05806 -1;04445 -1;06983 -1;05804 -1;08530 -1;06981 -1;09477 -1;07392 -1;10188 -1;08049 -1;10901 -1;10186 -1;11477 -1;10899 -1;11758 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01691 P002.0776;04206 P002.0782;04445 P002.0783;05804 P002.0784;06981 P002.0785;05806 P002.0786;06983 P002.0787;08530 P002.0788;09477 P002.0789;07392 P002.0790;08049 P002.0791;10186 P002.0792;10899 P002.0793;10188 P002.0794;10901 P002.0795;11477 P002.0796;11758 P002.0797"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01681 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-32357) 33554432, degreeTerms% "01681 1;01683 -1;05386 -1;05806 -1;06603 -1;06983 -1;08456 -1;08530 -1;09327 -1;09477 -1;09991 -1;10188 -1;10666 -1;10901 -1;11252 -1;11477 -1;11603 -1;11758 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01683 P002.0776;05386 P002.0816;05806 P002.0786;06603 P002.0800;06983 P002.0787;08456 P002.0808;08530 P002.0788;09327 P002.0801;09477 P002.0789;09991 P002.0812;10188 P002.0794;10666 P002.0804;10901 P002.0795;11252 P002.0810;11477 P002.0796;11603 P002.0805;11758 P002.0797"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01681 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-511987) 67108864, degreeTerms% "01681 1;01687 -1;04282 -1;04445 -1;06603 -1;06983 -1;06601 -1;06981 -1;09327 -1;09477 -1;07686 -1;08049 -1;10666 -1;10901 -1;10664 -1;10899 -1;11603 -1;11758 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01687 P002.0776;04282 P002.0818;04445 P002.0783;06601 P002.0799;06981 P002.0785;06603 P002.0800;06983 P002.0787;09327 P002.0801;09477 P002.0789;07686 P002.0819;08049 P002.0791;10664 P002.0803;10899 P002.0793;10666 P002.0804;10901 P002.0795;11603 P002.0805;11758 P002.0797"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01681 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1448833) 67108864, degreeTerms% "01681 1;01684 -1;05384 -1;05804 -1;08456 -1;08530 -1;06601 -1;06981 -1;09327 -1;09477 -1;09989 -1;10186 -1;11252 -1;11477 -1;10664 -1;10899 -1;11603 -1;11758 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01684 P002.0776;05384 P002.0807;05804 P002.0784;06601 P002.0799;06981 P002.0785;08456 P002.0808;08530 P002.0788;09327 P002.0801;09477 P002.0789;09989 P002.0809;10186 P002.0792;10664 P002.0803;10899 P002.0793;11252 P002.0810;11477 P002.0796;11603 P002.0805;11758 P002.0797"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (1, 2), (1, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01681 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-43155) 8388608, degreeTerms% "01681 1;01682 -1;07197 -1;07392 -1;09991 -1;10188 -1;07686 -1;08049 -1;10666 -1;10901 -1;09989 -1;10186 -1;11252 -1;11477 -1;10664 -1;10899 -1;11603 -1;11758 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01682 P002.0776;07197 P002.0811;07392 P002.0790;07686 P002.0819;08049 P002.0791;09989 P002.0809;10186 P002.0792;10664 P002.0803;10899 P002.0793;09991 P002.0812;10188 P002.0794;10666 P002.0804;10901 P002.0795;11252 P002.0810;11477 P002.0796;11603 P002.0805;11758 P002.0797"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05381 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-156851) 33554432, degreeTerms% "05381 1;05387 -1;16329 -1;17007 -1;17105 -1;18601 -1;18192 -1;18914 -1;22019 -1;22645 -1;18334 -1;22312 -1;19252 -1;22874 -1;25721 -1;25953 -1;26277 -1;26979 -1;24188 -1;24250 -1;24843 -1;26474 -1;26560 -1;26681 -1;28252 -1;28999 -1;27605 -1;28428 -1;27929 -1;29079 -1;29199 -1;29343 -1;29487 -1;29656 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05387 R002.0936;16329 R002.0937;17007 R002.0938;17105 R002.0939;18601 R002.0940;18192 R002.0941;18914 R002.0942;22019 R002.0943;22645 R002.0944;18334 R002.0945;22312 R002.0946;19252 R002.0947;22874 R002.0948;25721 R002.0949;25953 R002.0950;26277 R002.0951;26979 R002.0952;24188 R002.0953;24250 R002.0954;24843 R002.0955;26474 R002.0956;26560 R002.0957;26681 R002.0958;28252 R002.0959;28999 R003.0960;27605 R003.0961;28428 R003.0962;27929 R003.0963;29079 R003.0964;29199 R003.0965;29343 R003.0966;29487 R003.0967;29656 R003.0968"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05381 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-130317) 67108864, degreeTerms% "05381 1;05386 -1;16449 -1;17007 -1;18417 -1;18601 -1;18482 -1;18914 -1;22559 -1;22645 -1;22135 -1;22312 -1;22790 -1;22874 -1;25909 -1;25953 -1;26901 -1;26979 -1;22242 -1;24250 -1;25800 -1;26474 -1;26131 -1;26681 -1;28953 -1;28999 -1;28362 -1;28428 -1;29036 -1;29079 -1;29265 -1;29343 -1;29565 -1;29656 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05386 R002.0936;16449 R003.0969;17007 R002.0938;18417 R003.1002;18601 R002.0940;18482 R003.0971;18914 R002.0942;22559 R003.1003;22645 R002.0944;22135 R003.0973;22312 R002.0946;22790 R003.0974;22874 R002.0948;25909 R003.0975;25953 R002.0950;26901 R003.0976;26979 R002.0952;22242 R003.0977;24250 R002.0954;25800 R003.0978;26474 R002.0956;26131 R003.0979;26681 R002.0958;28953 R003.0980;28999 R003.0960;28362 R003.0981;28428 R003.0962;29036 R003.0982;29079 R003.0964;29265 R003.0983;29343 R003.0966;29565 R003.0984;29656 R003.0968"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05381 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (320607) 33554432, degreeTerms% "05381 1;05385 -1;16881 -1;17105 -1;18417 -1;18601 -1;21890 -1;22019 -1;22559 -1;22645 -1;19085 -1;19252 -1;22790 -1;22874 -1;26211 -1;26277 -1;26901 -1;26979 -1;24656 -1;24843 -1;25800 -1;26474 -1;28186 -1;28252 -1;28953 -1;28999 -1;27863 -1;27929 -1;29036 -1;29079 -1;29409 -1;29487 -1;29565 -1;29656 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05385 R002.0936;16881 R003.1010;17105 R002.0939;18417 R003.1002;18601 R002.0940;21890 R003.0986;22019 R002.0943;22559 R003.1003;22645 R002.0944;19085 R003.0987;19252 R002.0947;22790 R003.0974;22874 R002.0948;26211 R003.0988;26277 R002.0951;26901 R003.0976;26979 R002.0952;24656 R003.1011;24843 R002.0955;25800 R003.0978;26474 R002.0956;28186 R003.0990;28252 R002.0959;28953 R003.0980;28999 R003.0960;27863 R003.0991;27929 R003.0963;29036 R003.0982;29079 R003.0964;29409 R003.0992;29487 R003.0967;29565 R003.0984;29656 R003.0968"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05381 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-516589) 33554432, degreeTerms% "05381 1;05384 -1;17959 -1;18192 -1;18482 -1;18914 -1;21890 -1;22019 -1;22559 -1;22645 -1;25690 -1;25721 -1;25909 -1;25953 -1;26211 -1;26277 -1;26901 -1;26979 -1;25997 -1;26560 -1;26131 -1;26681 -1;28186 -1;28252 -1;28953 -1;28999 -1;29133 -1;29199 -1;29265 -1;29343 -1;29409 -1;29487 -1;29565 -1;29656 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05384 R002.0936;17959 R003.0993;18192 R002.0941;18482 R003.0971;18914 R002.0942;21890 R003.0986;22019 R002.0943;22559 R003.1003;22645 R002.0944;25690 R003.0994;25721 R002.0949;25909 R003.0975;25953 R002.0950;26211 R003.0988;26277 R002.0951;26901 R003.0976;26979 R002.0952;25997 R003.0995;26560 R002.0957;26131 R003.0979;26681 R002.0958;28186 R003.0990;28252 R002.0959;28953 R003.0980;28999 R003.0960;29133 R003.0996;29199 R003.0965;29265 R003.0983;29343 R003.0966;29409 R003.0992;29487 R003.0967;29565 R003.0984;29656 R003.0968"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05381 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (271589) 67108864, degreeTerms% "05381 1;05383 -1;18153 -1;18334 -1;22135 -1;22312 -1;19085 -1;19252 -1;22790 -1;22874 -1;25690 -1;25721 -1;25909 -1;25953 -1;26211 -1;26277 -1;26901 -1;26979 -1;27550 -1;27605 -1;28362 -1;28428 -1;27863 -1;27929 -1;29036 -1;29079 -1;29133 -1;29199 -1;29265 -1;29343 -1;29409 -1;29487 -1;29565 -1;29656 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05383 R002.0936;18153 R003.0997;18334 R002.0945;22135 R003.0973;22312 R002.0946;19085 R003.0987;19252 R002.0947;22790 R003.0974;22874 R002.0948;25690 R003.0994;25721 R002.0949;25909 R003.0975;25953 R002.0950;26211 R003.0988;26277 R002.0951;26901 R003.0976;26979 R002.0952;27550 R003.0998;27605 R003.0961;28362 R003.0981;28428 R003.0962;27863 R003.0991;27929 R003.0963;29036 R003.0982;29079 R003.0964;29133 R003.0996;29199 R003.0965;29265 R003.0983;29343 R003.0966;29409 R003.0992;29487 R003.0967;29565 R003.0984;29656 R003.0968"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05381 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (170065) 33554432, degreeTerms% "05381 1;05382 -1;21836 -1;24188 -1;22242 -1;24250 -1;24656 -1;24843 -1;25800 -1;26474 -1;25997 -1;26560 -1;26131 -1;26681 -1;28186 -1;28252 -1;28953 -1;28999 -1;27550 -1;27605 -1;28362 -1;28428 -1;27863 -1;27929 -1;29036 -1;29079 -1;29133 -1;29199 -1;29265 -1;29343 -1;29409 -1;29487 -1;29565 -1;29656 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05382 R002.0936;21836 R003.0999;24188 R002.0953;22242 R003.0977;24250 R002.0954;24656 R003.1011;24843 R002.0955;25800 R003.0978;26474 R002.0956;25997 R003.0995;26560 R002.0957;26131 R003.0979;26681 R002.0958;28186 R003.0990;28252 R002.0959;28953 R003.0980;28999 R003.0960;27550 R003.0998;27605 R003.0961;28362 R003.0981;28428 R003.0962;27863 R003.0991;27929 R003.0963;29036 R003.0982;29079 R003.0964;29133 R003.0996;29199 R003.0965;29265 R003.0983;29343 R003.0966;29409 R003.0992;29487 R003.0967;29565 R003.0984;29656 R003.0968"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02155 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-755223) 67108864, degreeTerms% "02155 1;02158 -1;05394 -1;06555 -1;07563 -1;09006 -1;08766 -1;09276 -1;12065 -1;12184 -1;10036 -1;12714 -1;11070 -1;13446 -1;13570 -1;13773 -1;14009 -1;14285 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02158 P003.0966;05394 P003.0991;06555 P003.0969;07563 P003.0984;09006 P003.0970;08766 P003.0992;09276 P003.0973;12065 P003.0986;12184 R003.1013;10036 P003.0993;12714 P003.0977;11070 P003.0988;13446 P003.1000;13570 P003.0994;13773 P003.0981;14009 P003.0990;14285 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02155 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (63943) 33554432, degreeTerms% "02155 1;02163 -1;04600 -1;06555 -1;06554 -1;09006 -1;06744 -1;09276 -1;09274 -1;12184 -1;12338 -1;12714 -1;12713 -1;13446 -1;12931 -1;13773 -1;13771 -1;14285 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02163 P003.0966;04600 P003.0967;06554 P003.0968;06555 P003.0969;09006 P003.0970;06744 P003.0971;09274 R003.1014;09276 P003.0973;12184 R003.1013;12338 P003.0975;12713 P003.0999;12714 P003.0977;13446 P003.1000;12931 P003.0979;13771 P003.0980;13773 P003.0981;14285 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 4), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02155 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1257561) 67108864, degreeTerms% "02155 1;02159 -1;05392 -1;07563 -1;06554 -1;09006 -1;08764 -1;12065 -1;09274 -1;12184 -1;10035 -1;11070 -1;12713 -1;13446 -1;13568 -1;14009 -1;13771 -1;14285 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02159 P003.0966;05392 P003.0983;06554 P003.0968;07563 P003.0984;09006 P003.0970;08764 P003.0985;09274 R003.1014;12065 P003.0986;12184 R003.1013;10035 P003.0987;12713 P003.0999;11070 P003.0988;13446 P003.1000;13568 P003.0989;13771 P003.0980;14009 P003.0990;14285 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05616
end
