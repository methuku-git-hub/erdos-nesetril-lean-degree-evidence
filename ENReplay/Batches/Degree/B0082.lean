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
namespace EN.Certificate.ReplayDegreeRows.Rows05248

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05213 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-410561) 67108864, degreeTerms% "05213 1;05218 -1;16437 -1;16969 -1;18406 -1;18557 -1;18467 -1;18886 -1;22547 -1;22612 -1;22116 -1;22281 -1;22764 -1;22851 -1;25865 -1;25920 -1;26839 -1;26917 -1;22226 -1;24237 -1;25783 -1;26459 -1;26106 -1;26652 -1;28919 -1;28965 -1;28322 -1;28388 -1;29014 -1;29057 -1;29241 -1;29319 -1;29541 -1;29632 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05218 R002.0936;16437 R003.0969;16969 R002.0938;18406 R003.0970;18557 R002.0940;18467 R003.0971;18886 R002.0942;22547 R003.0972;22612 R002.0944;22116 R003.0973;22281 R002.0946;22764 R003.0974;22851 R002.0948;25865 R003.0975;25920 R002.0950;26839 R003.0976;26917 R002.0952;22226 R003.0977;24237 R002.0954;25783 R003.0978;26459 R002.0956;26106 R003.0979;26652 R002.0958;28919 R003.0980;28965 R003.0960;28322 R003.0981;28388 R003.0962;29014 R003.0982;29057 R003.0964;29241 R003.0983;29319 R003.0966;29541 R003.0984;29632 R003.0968"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05213 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (589231) 67108864, degreeTerms% "05213 1;05217 -1;16880 -1;17087 -1;18406 -1;18557 -1;21858 -1;21989 -1;22547 -1;22612 -1;19062 -1;19232 -1;22764 -1;22851 -1;26171 -1;26237 -1;26839 -1;26917 -1;24654 -1;24811 -1;25783 -1;26459 -1;28135 -1;28201 -1;28919 -1;28965 -1;27823 -1;27889 -1;29014 -1;29057 -1;29385 -1;29463 -1;29541 -1;29632 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05217 R002.0936;16880 R003.0985;17087 R002.0939;18406 R003.0970;18557 R002.0940;21858 R003.0986;21989 R002.0943;22547 R003.0972;22612 R002.0944;19062 R003.0987;19232 R002.0947;22764 R003.0974;22851 R002.0948;26171 R003.0988;26237 R002.0951;26839 R003.0976;26917 R002.0952;24654 R003.0989;24811 R002.0955;25783 R003.0978;26459 R002.0956;28135 R003.0990;28201 R002.0959;28919 R003.0980;28965 R003.0960;27823 R003.0991;27889 R003.0963;29014 R003.0982;29057 R003.0964;29385 R003.0992;29463 R003.0967;29541 R003.0984;29632 R003.0968"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05213 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-193229) 67108864, degreeTerms% "05213 1;05216 -1;17942 -1;18155 -1;18467 -1;18886 -1;21858 -1;21989 -1;22547 -1;22612 -1;25668 -1;25695 -1;25865 -1;25920 -1;26171 -1;26237 -1;26839 -1;26917 -1;25982 -1;26542 -1;26106 -1;26652 -1;28135 -1;28201 -1;28919 -1;28965 -1;29109 -1;29175 -1;29241 -1;29319 -1;29385 -1;29463 -1;29541 -1;29632 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05216 R002.0936;17942 R003.0993;18155 R002.0941;18467 R003.0971;18886 R002.0942;21858 R003.0986;21989 R002.0943;22547 R003.0972;22612 R002.0944;25668 R003.0994;25695 R002.0949;25865 R003.0975;25920 R002.0950;26171 R003.0988;26237 R002.0951;26839 R003.0976;26917 R002.0952;25982 R003.0995;26542 R002.0957;26106 R003.0979;26652 R002.0958;28135 R003.0990;28201 R002.0959;28919 R003.0980;28965 R003.0960;29109 R003.0996;29175 R003.0965;29241 R003.0983;29319 R003.0966;29385 R003.0992;29463 R003.0967;29541 R003.0984;29632 R003.0968"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05213 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (937525) 67108864, degreeTerms% "05213 1;05215 -1;18127 -1;18307 -1;22116 -1;22281 -1;19062 -1;19232 -1;22764 -1;22851 -1;25668 -1;25695 -1;25865 -1;25920 -1;26171 -1;26237 -1;26839 -1;26917 -1;27519 -1;27574 -1;28322 -1;28388 -1;27823 -1;27889 -1;29014 -1;29057 -1;29109 -1;29175 -1;29241 -1;29319 -1;29385 -1;29463 -1;29541 -1;29632 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05215 R002.0936;18127 R003.0997;18307 R002.0945;22116 R003.0973;22281 R002.0946;19062 R003.0987;19232 R002.0947;22764 R003.0974;22851 R002.0948;25668 R003.0994;25695 R002.0949;25865 R003.0975;25920 R002.0950;26171 R003.0988;26237 R002.0951;26839 R003.0976;26917 R002.0952;27519 R003.0998;27574 R003.0961;28322 R003.0981;28388 R003.0962;27823 R003.0991;27889 R003.0963;29014 R003.0982;29057 R003.0964;29109 R003.0996;29175 R003.0965;29241 R003.0983;29319 R003.0966;29385 R003.0992;29463 R003.0967;29541 R003.0984;29632 R003.0968"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05213 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-531237) 67108864, degreeTerms% "05213 1;05214 -1;21822 -1;24175 -1;22226 -1;24237 -1;24654 -1;24811 -1;25783 -1;26459 -1;25982 -1;26542 -1;26106 -1;26652 -1;28135 -1;28201 -1;28919 -1;28965 -1;27519 -1;27574 -1;28322 -1;28388 -1;27823 -1;27889 -1;29014 -1;29057 -1;29109 -1;29175 -1;29241 -1;29319 -1;29385 -1;29463 -1;29541 -1;29632 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05214 R002.0936;21822 R003.0999;24175 R002.0953;22226 R003.0977;24237 R002.0954;24654 R003.0989;24811 R002.0955;25783 R003.0978;26459 R002.0956;25982 R003.0995;26542 R002.0957;26106 R003.0979;26652 R002.0958;28135 R003.0990;28201 R002.0959;28919 R003.0980;28965 R003.0960;27519 R003.0998;27574 R003.0961;28322 R003.0981;28388 R003.0962;27823 R003.0991;27889 R003.0963;29014 R003.0982;29057 R003.0964;29109 R003.0996;29175 R003.0965;29241 R003.0983;29319 R003.0966;29385 R003.0992;29463 R003.0967;29541 R003.0984;29632 R003.0968"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00563 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-444409) 67108864, degreeTerms% "00563 1;00572 -1;01480 -1;02817 -1;01772 -1;03304 -1;02856 -1;03559 -1;03319 -1;03682 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00572 P001.0478;01480 P002.0776;01772 P002.0769;02817 P002.0777;03304 P002.0771;02856 P002.0778;03319 P002.0773;03559 P002.0779;03682 P002.0775"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00563 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-609255) 67108864, degreeTerms% "00563 1;00565 -1;02105 -1;02817 -1;02874 -1;03304 -1;03215 -1;03559 -1;03573 -1;03682 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00565 P001.0478;02105 P002.0780;02817 P002.0777;02874 P002.0770;03304 P002.0771;03215 P002.0781;03559 P002.0779;03573 P002.0774;03682 P002.0775"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00563 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-552877) 67108864, degreeTerms% "00563 1;00568 -1;01512 -1;01772 -1;02874 -1;03304 -1;02893 -1;03319 -1;03573 -1;03682 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00568 P001.0478;01512 P002.0768;01772 P002.0769;02874 P002.0770;03304 P002.0771;02893 P002.0772;03319 P002.0773;03573 P002.0774;03682 P002.0775"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 1), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00563 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1351573) 67108864, degreeTerms% "00563 1;00564 -1;02230 -1;02856 -1;03215 -1;03559 -1;02893 -1;03319 -1;03573 -1;03682 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00564 P001.0478;02230 P002.0814;02856 P002.0778;02893 P002.0772;03319 P002.0773;03215 P002.0781;03559 P002.0779;03573 P002.0774;03682 P002.0775"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02096 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (296113) 33554432, degreeTerms% "02096 1;02100 -1;05226 -1;06436 -1;07484 -1;08940 -1;08689 -1;09208 -1;12040 -1;12160 -1;09812 -1;12599 -1;10982 -1;13400 -1;13509 -1;13712 -1;13989 -1;14265 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02100 P003.0966;05226 P003.0983;06436 P003.0968;07484 P003.0984;08940 P003.0970;08689 P003.0985;09208 P003.0972;12040 P003.0986;12160 P003.0974;09812 P003.0987;12599 P003.0976;10982 P003.0988;13400 P003.0978;13509 P003.0989;13712 P003.0980;13989 P003.0990;14265 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02096 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-457281) 67108864, degreeTerms% "02096 1;02105 -1;04582 -1;06436 -1;06484 -1;08940 -1;06707 -1;09208 -1;09247 -1;12160 -1;12393 -1;12599 -1;12619 -1;13400 -1;12925 -1;13712 -1;13757 -1;14265 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02105 P003.0966;04582 P003.0967;06436 P003.0968;06484 P003.0969;08940 P003.0970;06707 P003.0971;09208 P003.0972;09247 P003.0973;12160 P003.0974;12393 P003.0975;12599 P003.0976;12619 P003.1002;13400 P003.0978;12925 P003.0979;13712 P003.0980;13757 P003.0981;14265 P003.0982"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02096 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (997) 16777216, degreeTerms% "02096 1;02099 -1;05287 -1;07484 -1;06484 -1;08940 -1;08736 -1;12040 -1;09247 -1;12160 -1;09832 -1;10982 -1;12619 -1;13400 -1;13554 -1;13989 -1;13757 -1;14265 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02099 P003.0966;05287 P003.0991;06484 P003.0969;07484 P003.0984;08940 P003.0970;08736 P003.0992;09247 P003.0973;12040 P003.0986;12160 P003.0974;09832 P003.0993;12619 P003.1002;10982 P003.0988;13400 P003.0978;13554 P003.0994;13757 P003.0981;13989 P003.0990;14265 P003.0982"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02096 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-217363) 16777216, degreeTerms% "02096 1;02098 -1;05861 -1;08689 -1;06707 -1;09208 -1;08736 -1;12040 -1;09247 -1;12160 -1;12792 -1;13509 -1;12925 -1;13712 -1;13554 -1;13989 -1;13757 -1;14265 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02098 P003.0966;05861 P003.0995;06707 P003.0971;08689 P003.0985;09208 P003.0972;08736 P003.0992;09247 P003.0973;12040 P003.0986;12160 P003.0974;12792 P003.0996;12925 P003.0979;13509 P003.0989;13712 P003.0980;13554 P003.0994;13757 P003.0981;13989 P003.0990;14265 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 2), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02096 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (145551) 67108864, degreeTerms% "02096 1;02097 -1;08607 -1;09812 -1;12393 -1;12599 -1;09832 -1;10982 -1;12619 -1;13400 -1;12792 -1;13509 -1;12925 -1;13712 -1;13554 -1;13989 -1;13757 -1;14265 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02097 P003.0966;08607 P003.0997;12393 P003.0975;09812 P003.0987;12599 P003.0976;09832 P003.0993;12619 P003.1002;10982 P003.0988;13400 P003.0978;12792 P003.0996;12925 P003.0979;13509 P003.0989;13712 P003.0980;13554 P003.0994;13757 P003.0981;13989 P003.0990;14265 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01468 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-143653) 67108864, degreeTerms% "01468 1;01480 -1;04135 -1;05696 -1;04380 -1;06821 -1;05707 -1;08492 -1;06826 -1;09372 -1;07310 -1;10066 -1;07887 -1;10741 -1;10078 -1;11310 -1;10753 -1;11645 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01480 P002.0776;04135 P002.0782;04380 P002.0783;05696 P002.0784;06821 P002.0785;05707 P002.0786;06826 P002.0787;08492 P002.0788;09372 P002.0789;07310 P002.0790;07887 P002.0791;10066 P002.0792;10741 P002.0793;10078 P002.0794;10753 P002.0795;11310 P002.0796;11645 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01468 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-228805) 33554432, degreeTerms% "01468 1;01471 -1;05225 -1;05696 -1;06414 -1;06821 -1;08355 -1;08492 -1;09187 -1;09372 -1;09809 -1;10066 -1;10421 -1;10741 -1;11085 -1;11310 -1;11490 -1;11645 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01471 P002.0776;05225 P002.0807;05696 P002.0784;06414 P002.0799;06821 P002.0785;08355 P002.0808;08492 P002.0788;09187 P002.0801;09372 P002.0789;09809 P002.0809;10066 P002.0792;10421 P002.0803;10741 P002.0793;11085 P002.0810;11310 P002.0796;11490 P002.0805;11645 P002.0797"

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

end EN.Certificate.ReplayDegreeRows.Rows05248
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05264

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01468 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-842837) 67108864, degreeTerms% "01468 1;01475 -1;04263 -1;04380 -1;06414 -1;06821 -1;06419 -1;06826 -1;09187 -1;09372 -1;07639 -1;07887 -1;10421 -1;10741 -1;10433 -1;10753 -1;11490 -1;11645 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01475 P002.0776;04263 P002.0798;04380 P002.0783;06414 P002.0799;06821 P002.0785;06419 P002.0800;06826 P002.0787;09187 P002.0801;09372 P002.0789;07639 P002.0802;07887 P002.0791;10421 P002.0803;10741 P002.0793;10433 P002.0804;10753 P002.0795;11490 P002.0805;11645 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01468 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-516907) 33554432, degreeTerms% "01468 1;01470 -1;05272 -1;05707 -1;08355 -1;08492 -1;06419 -1;06826 -1;09187 -1;09372 -1;09821 -1;10078 -1;11085 -1;11310 -1;10433 -1;10753 -1;11490 -1;11645 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01470 P002.0776;05272 P002.0816;05707 P002.0786;06419 P002.0800;06826 P002.0787;08355 P002.0808;08492 P002.0788;09187 P002.0801;09372 P002.0789;09821 P002.0812;10078 P002.0794;10433 P002.0804;10753 P002.0795;11085 P002.0810;11310 P002.0796;11490 P002.0805;11645 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01468 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1071309) 67108864, degreeTerms% "01468 1;01469 -1;07111 -1;07310 -1;09809 -1;10066 -1;07639 -1;07887 -1;10421 -1;10741 -1;09821 -1;10078 -1;11085 -1;11310 -1;10433 -1;10753 -1;11490 -1;11645 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01469 P002.0776;07111 P002.0811;07310 P002.0790;07639 P002.0802;07887 P002.0791;09809 P002.0809;10066 P002.0792;10421 P002.0803;10741 P002.0793;09821 P002.0812;10078 P002.0794;10433 P002.0804;10753 P002.0795;11085 P002.0810;11310 P002.0796;11490 P002.0805;11645 P002.0797"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05220 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-962099) 67108864, degreeTerms% "05220 1;05226 -1;16305 -1;16970 -1;17081 -1;18558 -1;18157 -1;18888 -1;21990 -1;22613 -1;18299 -1;22272 -1;19226 -1;22844 -1;25698 -1;25923 -1;26228 -1;26918 -1;24178 -1;24240 -1;24802 -1;26462 -1;26547 -1;26658 -1;28202 -1;28966 -1;27566 -1;28379 -1;27880 -1;29047 -1;29176 -1;29320 -1;29464 -1;29633 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05226 R002.0936;16305 R002.0937;16970 R002.0938;17081 R002.0939;18558 R002.0940;18157 R002.0941;18888 R002.0942;21990 R002.0943;22613 R002.0944;18299 R002.0945;22272 R002.0946;19226 R002.0947;22844 R002.0948;25698 R002.0949;25923 R002.0950;26228 R002.0951;26918 R002.0952;24178 R002.0953;24240 R002.0954;24802 R002.0955;26462 R002.0956;26547 R002.0957;26658 R002.0958;28202 R002.0959;28966 R003.0960;27566 R003.0961;28379 R003.0962;27880 R003.0963;29047 R003.0964;29176 R003.0965;29320 R003.0966;29464 R003.0967;29633 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05220 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-46555) 16777216, degreeTerms% "05220 1;05225 -1;16440 -1;16970 -1;18407 -1;18558 -1;18472 -1;18888 -1;22548 -1;22613 -1;22109 -1;22272 -1;22755 -1;22844 -1;25867 -1;25923 -1;26840 -1;26918 -1;22232 -1;24240 -1;25787 -1;26462 -1;26112 -1;26658 -1;28920 -1;28966 -1;28313 -1;28379 -1;29004 -1;29047 -1;29242 -1;29320 -1;29542 -1;29633 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05225 R002.0936;16440 R003.0969;16970 R002.0938;18407 R003.0970;18558 R002.0940;18472 R003.0971;18888 R002.0942;22548 R003.0972;22613 R002.0944;22109 R003.0973;22272 R002.0946;22755 R003.0974;22844 R002.0948;25867 R003.0975;25923 R002.0950;26840 R003.0976;26918 R002.0952;22232 R003.0977;24240 R002.0954;25787 R003.0978;26462 R002.0956;26112 R003.0979;26658 R002.0958;28920 R003.0980;28966 R003.0960;28313 R003.0981;28379 R003.0962;29004 R003.0982;29047 R003.0964;29242 R003.0983;29320 R003.0966;29542 R003.0984;29633 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05220 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (525289) 33554432, degreeTerms% "05220 1;05224 -1;16876 -1;17081 -1;18407 -1;18558 -1;21859 -1;21990 -1;22548 -1;22613 -1;19054 -1;19226 -1;22755 -1;22844 -1;26162 -1;26228 -1;26840 -1;26918 -1;24649 -1;24802 -1;25787 -1;26462 -1;28136 -1;28202 -1;28920 -1;28966 -1;27814 -1;27880 -1;29004 -1;29047 -1;29386 -1;29464 -1;29542 -1;29633 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05224 R002.0936;16876 R003.0985;17081 R002.0939;18407 R003.0970;18558 R002.0940;21859 R003.0986;21990 R002.0943;22548 R003.0972;22613 R002.0944;19054 R003.0987;19226 R002.0947;22755 R003.0974;22844 R002.0948;26162 R003.0988;26228 R002.0951;26840 R003.0976;26918 R002.0952;24649 R003.0989;24802 R002.0955;25787 R003.0978;26462 R002.0956;28136 R003.0990;28202 R002.0959;28920 R003.0980;28966 R003.0960;27814 R003.0991;27880 R003.0963;29004 R003.0982;29047 R003.0964;29386 R003.0992;29464 R003.0967;29542 R003.0984;29633 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05220 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (2101) 1048576, degreeTerms% "05220 1;05223 -1;17944 -1;18157 -1;18472 -1;18888 -1;21859 -1;21990 -1;22548 -1;22613 -1;25670 -1;25698 -1;25867 -1;25923 -1;26162 -1;26228 -1;26840 -1;26918 -1;25987 -1;26547 -1;26112 -1;26658 -1;28136 -1;28202 -1;28920 -1;28966 -1;29110 -1;29176 -1;29242 -1;29320 -1;29386 -1;29464 -1;29542 -1;29633 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05223 R002.0936;17944 R003.0993;18157 R002.0941;18472 R003.0971;18888 R002.0942;21859 R003.0986;21990 R002.0943;22548 R003.0972;22613 R002.0944;25670 R003.0994;25698 R002.0949;25867 R003.0975;25923 R002.0950;26162 R003.0988;26228 R002.0951;26840 R003.0976;26918 R002.0952;25987 R003.0995;26547 R002.0957;26112 R003.0979;26658 R002.0958;28136 R003.0990;28202 R002.0959;28920 R003.0980;28966 R003.0960;29110 R003.0996;29176 R003.0965;29242 R003.0983;29320 R003.0966;29386 R003.0992;29464 R003.0967;29542 R003.0984;29633 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05220 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-395257) 67108864, degreeTerms% "05220 1;05222 -1;18120 -1;18299 -1;22109 -1;22272 -1;19054 -1;19226 -1;22755 -1;22844 -1;25670 -1;25698 -1;25867 -1;25923 -1;26162 -1;26228 -1;26840 -1;26918 -1;27511 -1;27566 -1;28313 -1;28379 -1;27814 -1;27880 -1;29004 -1;29047 -1;29110 -1;29176 -1;29242 -1;29320 -1;29386 -1;29464 -1;29542 -1;29633 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05222 R002.0936;18120 R003.0997;18299 R002.0945;22109 R003.0973;22272 R002.0946;19054 R003.0987;19226 R002.0947;22755 R003.0974;22844 R002.0948;25670 R003.0994;25698 R002.0949;25867 R003.0975;25923 R002.0950;26162 R003.0988;26228 R002.0951;26840 R003.0976;26918 R002.0952;27511 R003.0998;27566 R003.0961;28313 R003.0981;28379 R003.0962;27814 R003.0991;27880 R003.0963;29004 R003.0982;29047 R003.0964;29110 R003.0996;29176 R003.0965;29242 R003.0983;29320 R003.0966;29386 R003.0992;29464 R003.0967;29542 R003.0984;29633 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05220 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-79411) 67108864, degreeTerms% "05220 1;05221 -1;21827 -1;24178 -1;22232 -1;24240 -1;24649 -1;24802 -1;25787 -1;26462 -1;25987 -1;26547 -1;26112 -1;26658 -1;28136 -1;28202 -1;28920 -1;28966 -1;27511 -1;27566 -1;28313 -1;28379 -1;27814 -1;27880 -1;29004 -1;29047 -1;29110 -1;29176 -1;29242 -1;29320 -1;29386 -1;29464 -1;29542 -1;29633 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05221 R002.0936;21827 R003.0999;24178 R002.0953;22232 R003.0977;24240 R002.0954;24649 R003.0989;24802 R002.0955;25787 R003.0978;26462 R002.0956;25987 R003.0995;26547 R002.0957;26112 R003.0979;26658 R002.0958;28136 R003.0990;28202 R002.0959;28920 R003.0980;28966 R003.0960;27511 R003.0998;27566 R003.0961;28313 R003.0981;28379 R003.0962;27814 R003.0991;27880 R003.0963;29004 R003.0982;29047 R003.0964;29110 R003.0996;29176 R003.0965;29242 R003.0983;29320 R003.0966;29386 R003.0992;29464 R003.0967;29542 R003.0984;29633 R003.0968"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00624 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-240173) 67108864, degreeTerms% "00624 1;00631 -1;01554 -1;02838 -1;01804 -1;03390 -1;02836 -1;03546 -1;03388 -1;03727 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00631 P001.0478;01554 P002.0776;01804 P002.0769;02836 P002.0817;03388 P002.0771;02838 P002.0820;03390 P002.0773;03546 P002.0813;03727 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00624 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (13217) 16777216, degreeTerms% "00624 1;00625 -1;02126 -1;02838 -1;03047 -1;03390 -1;03160 -1;03546 -1;03624 -1;03727 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00625 P001.0478;02126 P002.0814;02838 P002.0820;03047 P002.0772;03390 P002.0773;03160 P002.0781;03546 P002.0813;03624 P002.0774;03727 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00624 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-751059) 16777216, degreeTerms% "00624 1;00628 -1;01687 -1;01804 -1;03047 -1;03390 -1;03045 -1;03388 -1;03624 -1;03727 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00628 P001.0478;01687 P002.0768;01804 P002.0769;03045 P002.0770;03388 P002.0771;03047 P002.0772;03390 P002.0773;03624 P002.0774;03727 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 3), #[1, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00624 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-3353789) 67108864, degreeTerms% "00624 1;00626 -1;02119 -1;02836 -1;03160 -1;03546 -1;03045 -1;03388 -1;03624 -1;03727 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00626 P001.0478;02119 P002.0780;02836 P002.0817;03045 P002.0770;03388 P002.0771;03160 P002.0781;03546 P002.0813;03624 P002.0774;03727 P002.0775"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02117 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (10403) 67108864, degreeTerms% "02117 1;02121 -1;05233 -1;06443 -1;07509 -1;08954 -1;08682 -1;09201 -1;12047 -1;12166 -1;09875 -1;12663 -1;11014 -1;13432 -1;13502 -1;13705 -1;13996 -1;14272 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02121 P003.0966;05233 P003.0983;06443 P003.0968;07509 P003.0984;08954 P003.0970;08682 P003.0985;09201 P003.0972;12047 P003.0986;12166 P003.0974;09875 P003.0987;12663 P003.0976;11014 P003.0988;13432 P003.0978;13502 P003.0989;13705 P003.0980;13996 P003.0990;14272 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02117 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-672549) 67108864, degreeTerms% "02117 1;02126 -1;04588 -1;06443 -1;06505 -1;08954 -1;06686 -1;09201 -1;09261 -1;12166 -1;12399 -1;12663 -1;12706 -1;13432 -1;12911 -1;13705 -1;13764 -1;14272 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02126 P003.0966;04588 P003.0967;06443 P003.0968;06505 P003.0969;08954 P003.0970;06686 P003.0971;09201 P003.0972;09261 P003.0973;12166 P003.0974;12399 P003.0975;12663 P003.0976;12706 P003.0977;13432 P003.0978;12911 P003.0979;13705 P003.0980;13764 P003.0981;14272 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02117 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-816041) 67108864, degreeTerms% "02117 1;02120 -1;05385 -1;07509 -1;06505 -1;08954 -1;08750 -1;12047 -1;09261 -1;12166 -1;09993 -1;11014 -1;12706 -1;13432 -1;13561 -1;13996 -1;13764 -1;14272 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02120 P003.0966;05385 P003.0991;06505 P003.0969;07509 P003.0984;08954 P003.0970;08750 P003.0992;09261 P003.0973;12047 P003.0986;12166 P003.0974;09993 P003.0993;12706 P003.0977;11014 P003.0988;13432 P003.0978;13561 P003.0994;13764 P003.0981;13996 P003.0990;14272 P003.0982"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05264
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05280

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02117 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (170045) 67108864, degreeTerms% "02117 1;02119 -1;05844 -1;08682 -1;06686 -1;09201 -1;08750 -1;12047 -1;09261 -1;12166 -1;12783 -1;13502 -1;12911 -1;13705 -1;13561 -1;13996 -1;13764 -1;14272 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02119 P003.0966;05844 P003.0995;06686 P003.0971;08682 P003.0985;09201 P003.0972;08750 P003.0992;09261 P003.0973;12047 P003.0986;12166 P003.0974;12783 P003.1003;12911 P003.0979;13502 P003.0989;13705 P003.0980;13561 P003.0994;13764 P003.0981;13996 P003.0990;14272 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (1, 3), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02117 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-287185) 8388608, degreeTerms% "02117 1;02118 -1;08628 -1;09875 -1;12399 -1;12663 -1;09993 -1;11014 -1;12706 -1;13432 -1;12783 -1;13502 -1;12911 -1;13705 -1;13561 -1;13996 -1;13764 -1;14272 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02118 P003.0966;08628 P003.0997;12399 P003.0975;09875 P003.0987;12663 P003.0976;09993 P003.0993;12706 P003.0977;11014 P003.0988;13432 P003.0978;12783 P003.1003;12911 P003.0979;13502 P003.0989;13705 P003.0980;13561 P003.0994;13764 P003.0981;13996 P003.0990;14272 P003.0982"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01544 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2339555) 67108864, degreeTerms% "01544 1;01554 -1;04158 -1;05703 -1;04403 -1;06872 -1;05701 -1;08487 -1;06870 -1;09410 -1;07363 -1;10120 -1;07989 -1;10802 -1;10119 -1;11349 -1;10801 -1;11689 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01554 P002.0776;04158 P002.0782;04403 P002.0783;05701 P002.0823;06870 P002.0785;05703 P002.0824;06872 P002.0787;08487 P002.0815;09410 P002.0789;07363 P002.0790;07989 P002.0791;10119 P002.0827;10801 P002.0828;10120 P002.0825;10802 P002.0826;11349 P002.0796;11689 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01544 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-100761) 4194304, degreeTerms% "01544 1;01546 -1;05232 -1;05703 -1;06470 -1;06872 -1;08348 -1;08487 -1;09226 -1;09410 -1;09872 -1;10120 -1;10491 -1;10802 -1;11124 -1;11349 -1;11534 -1;11689 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01546 P002.0776;05232 P002.0816;05703 P002.0824;06470 P002.0800;06872 P002.0787;08348 P002.0808;08487 P002.0815;09226 P002.0801;09410 P002.0789;09872 P002.0812;10120 P002.0825;10491 P002.0804;10802 P002.0826;11124 P002.0810;11349 P002.0796;11534 P002.0805;11689 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01544 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (423349) 67108864, degreeTerms% "01544 1;01550 -1;04282 -1;04403 -1;06470 -1;06872 -1;06468 -1;06870 -1;09226 -1;09410 -1;07686 -1;07989 -1;10491 -1;10802 -1;10489 -1;10801 -1;11534 -1;11689 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01550 P002.0776;04282 P002.0798;04403 P002.0783;06468 P002.0799;06870 P002.0785;06470 P002.0800;06872 P002.0787;09226 P002.0801;09410 P002.0789;07686 P002.0802;07989 P002.0791;10489 P002.0803;10801 P002.0828;10491 P002.0804;10802 P002.0826;11534 P002.0805;11689 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01544 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3116119) 67108864, degreeTerms% "01544 1;01547 -1;05230 -1;05701 -1;08348 -1;08487 -1;06468 -1;06870 -1;09226 -1;09410 -1;09870 -1;10119 -1;11124 -1;11349 -1;10489 -1;10801 -1;11534 -1;11689 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01547 P002.0776;05230 P002.0807;05701 P002.0823;06468 P002.0799;06870 P002.0785;08348 P002.0808;08487 P002.0815;09226 P002.0801;09410 P002.0789;09870 P002.0809;10119 P002.0827;10489 P002.0803;10801 P002.0828;11124 P002.0810;11349 P002.0796;11534 P002.0805;11689 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 3), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01544 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-18239) 16777216, degreeTerms% "01544 1;01545 -1;07163 -1;07363 -1;09872 -1;10120 -1;07686 -1;07989 -1;10491 -1;10802 -1;09870 -1;10119 -1;11124 -1;11349 -1;10489 -1;10801 -1;11534 -1;11689 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01545 P002.0776;07163 P002.0811;07363 P002.0790;07686 P002.0802;07989 P002.0791;09870 P002.0809;10119 P002.0827;10489 P002.0803;10801 P002.0828;09872 P002.0812;10120 P002.0825;10491 P002.0804;10802 P002.0826;11124 P002.0810;11349 P002.0796;11534 P002.0805;11689 P002.0797"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05227 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (313717) 33554432, degreeTerms% "05227 1;05233 -1;16306 -1;16971 -1;17088 -1;18560 -1;18156 -1;18887 -1;21991 -1;22614 -1;18309 -1;22283 -1;19234 -1;22853 -1;25697 -1;25922 -1;26238 -1;26919 -1;24180 -1;24241 -1;24814 -1;26463 -1;26546 -1;26657 -1;28203 -1;28967 -1;27575 -1;28389 -1;27890 -1;29058 -1;29177 -1;29321 -1;29465 -1;29634 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05233 R002.0936;16306 R002.0937;16971 R002.0938;17088 R002.0939;18560 R002.0940;18156 R002.0941;18887 R002.0942;21991 R002.0943;22614 R002.0944;18309 R002.0945;22283 R002.0946;19234 R002.0947;22853 R002.0948;25697 R002.0949;25922 R002.0950;26238 R002.0951;26919 R002.0952;24180 R002.0953;24241 R003.1000;24814 R002.0955;26463 R003.1001;26546 R002.0957;26657 R002.0958;28203 R002.0959;28967 R003.0960;27575 R003.0961;28389 R003.0962;27890 R003.0963;29058 R003.0964;29177 R003.0965;29321 R003.0966;29465 R003.0967;29634 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05227 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (432083) 67108864, degreeTerms% "05227 1;05232 -1;16441 -1;16971 -1;18408 -1;18560 -1;18471 -1;18887 -1;22549 -1;22614 -1;22117 -1;22283 -1;22765 -1;22853 -1;25866 -1;25922 -1;26841 -1;26919 -1;22233 -1;24241 -1;25789 -1;26463 -1;26110 -1;26657 -1;28921 -1;28967 -1;28323 -1;28389 -1;29015 -1;29058 -1;29243 -1;29321 -1;29543 -1;29634 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05232 R002.0936;16441 R003.0969;16971 R002.0938;18408 R003.0970;18560 R002.0940;18471 R003.0971;18887 R002.0942;22549 R003.0972;22614 R002.0944;22117 R003.0973;22283 R002.0946;22765 R003.0974;22853 R002.0948;25866 R003.0975;25922 R002.0950;26841 R003.0976;26919 R002.0952;22233 R003.0977;24241 R003.1000;25789 R003.0978;26463 R003.1001;26110 R003.0979;26657 R002.0958;28921 R003.0980;28967 R003.0960;28323 R003.0981;28389 R003.0962;29015 R003.0982;29058 R003.0964;29243 R003.0983;29321 R003.0966;29543 R003.0984;29634 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05227 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1573639) 67108864, degreeTerms% "05227 1;05231 -1;16881 -1;17088 -1;18408 -1;18560 -1;21860 -1;21991 -1;22549 -1;22614 -1;19063 -1;19234 -1;22765 -1;22853 -1;26172 -1;26238 -1;26841 -1;26919 -1;24656 -1;24814 -1;25789 -1;26463 -1;28137 -1;28203 -1;28921 -1;28967 -1;27824 -1;27890 -1;29015 -1;29058 -1;29387 -1;29465 -1;29543 -1;29634 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05231 R002.0936;16881 R003.0985;17088 R002.0939;18408 R003.0970;18560 R002.0940;21860 R003.0986;21991 R002.0943;22549 R003.0972;22614 R002.0944;19063 R003.0987;19234 R002.0947;22765 R003.0974;22853 R002.0948;26172 R003.0988;26238 R002.0951;26841 R003.0976;26919 R002.0952;24656 R003.0989;24814 R002.0955;25789 R003.0978;26463 R003.1001;28137 R003.0990;28203 R002.0959;28921 R003.0980;28967 R003.0960;27824 R003.0991;27890 R003.0963;29015 R003.0982;29058 R003.0964;29387 R003.0992;29465 R003.0967;29543 R003.0984;29634 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05227 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-427945) 33554432, degreeTerms% "05227 1;05230 -1;17943 -1;18156 -1;18471 -1;18887 -1;21860 -1;21991 -1;22549 -1;22614 -1;25669 -1;25697 -1;25866 -1;25922 -1;26172 -1;26238 -1;26841 -1;26919 -1;25985 -1;26546 -1;26110 -1;26657 -1;28137 -1;28203 -1;28921 -1;28967 -1;29111 -1;29177 -1;29243 -1;29321 -1;29387 -1;29465 -1;29543 -1;29634 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05230 R002.0936;17943 R003.0993;18156 R002.0941;18471 R003.0971;18887 R002.0942;21860 R003.0986;21991 R002.0943;22549 R003.0972;22614 R002.0944;25669 R003.0994;25697 R002.0949;25866 R003.0975;25922 R002.0950;26172 R003.0988;26238 R002.0951;26841 R003.0976;26919 R002.0952;25985 R003.0995;26546 R002.0957;26110 R003.0979;26657 R002.0958;28137 R003.0990;28203 R002.0959;28921 R003.0980;28967 R003.0960;29111 R003.0996;29177 R003.0965;29243 R003.0983;29321 R003.0966;29387 R003.0992;29465 R003.0967;29543 R003.0984;29634 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05227 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-76775) 16777216, degreeTerms% "05227 1;05229 -1;18128 -1;18309 -1;22117 -1;22283 -1;19063 -1;19234 -1;22765 -1;22853 -1;25669 -1;25697 -1;25866 -1;25922 -1;26172 -1;26238 -1;26841 -1;26919 -1;27520 -1;27575 -1;28323 -1;28389 -1;27824 -1;27890 -1;29015 -1;29058 -1;29111 -1;29177 -1;29243 -1;29321 -1;29387 -1;29465 -1;29543 -1;29634 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05229 R002.0936;18128 R003.0997;18309 R002.0945;22117 R003.0973;22283 R002.0946;19063 R003.0987;19234 R002.0947;22765 R003.0974;22853 R002.0948;25669 R003.0994;25697 R002.0949;25866 R003.0975;25922 R002.0950;26172 R003.0988;26238 R002.0951;26841 R003.0976;26919 R002.0952;27520 R003.0998;27575 R003.0961;28323 R003.0981;28389 R003.0962;27824 R003.0991;27890 R003.0963;29015 R003.0982;29058 R003.0964;29111 R003.0996;29177 R003.0965;29243 R003.0983;29321 R003.0966;29387 R003.0992;29465 R003.0967;29543 R003.0984;29634 R003.0968"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05227 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-786251) 67108864, degreeTerms% "05227 1;05228 -1;21828 -1;24180 -1;22233 -1;24241 -1;24656 -1;24814 -1;25789 -1;26463 -1;25985 -1;26546 -1;26110 -1;26657 -1;28137 -1;28203 -1;28921 -1;28967 -1;27520 -1;27575 -1;28323 -1;28389 -1;27824 -1;27890 -1;29015 -1;29058 -1;29111 -1;29177 -1;29243 -1;29321 -1;29387 -1;29465 -1;29543 -1;29634 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05228 R002.0936;21828 R003.0999;24180 R002.0953;22233 R003.0977;24241 R003.1000;24656 R003.0989;24814 R002.0955;25789 R003.0978;26463 R003.1001;25985 R003.0995;26546 R002.0957;26110 R003.0979;26657 R002.0958;28137 R003.0990;28203 R002.0959;28921 R003.0980;28967 R003.0960;27520 R003.0998;27575 R003.0961;28323 R003.0981;28389 R003.0962;27824 R003.0991;27890 R003.0963;29015 R003.0982;29058 R003.0964;29111 R003.0996;29177 R003.0965;29243 R003.0983;29321 R003.0966;29387 R003.0992;29465 R003.0967;29543 R003.0984;29634 R003.0968"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01563 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (101019) 8388608, degreeTerms% "01563 1;01575 -1;04165 -1;05717 -1;04409 -1;06879 -1;05755 -1;08498 -1;06918 -1;09416 -1;07338 -1;10120 -1;07957 -1;10802 -1;10146 -1;11356 -1;10833 -1;11696 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01575 P002.0776;04165 P002.0782;04409 P002.0783;05717 P002.0823;06879 P002.0785;05755 P002.0824;06918 P002.0787;08498 P002.0815;09416 P002.0789;07338 P002.0790;07957 P002.0791;10120 P002.0792;10802 P002.0793;10146 P002.0794;10833 P002.0795;11356 P002.0796;11696 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01563 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-1086247) 67108864, degreeTerms% "01563 1;01566 -1;05239 -1;05717 -1;06477 -1;06879 -1;08362 -1;08498 -1;09233 -1;09416 -1;09865 -1;10120 -1;10484 -1;10802 -1;11131 -1;11356 -1;11541 -1;11696 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01566 P002.0776;05239 P002.0807;05717 P002.0823;06477 P002.0799;06879 P002.0785;08362 P002.0808;08498 P002.0815;09233 P002.0801;09416 P002.0789;09865 P002.0809;10120 P002.0792;10484 P002.0803;10802 P002.0793;11131 P002.0810;11356 P002.0796;11541 P002.0805;11696 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01563 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (721649) 67108864, degreeTerms% "01563 1;01570 -1;04289 -1;04409 -1;06477 -1;06879 -1;06517 -1;06918 -1;09233 -1;09416 -1;07656 -1;07957 -1;10484 -1;10802 -1;10538 -1;10833 -1;11541 -1;11696 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01570 P002.0776;04289 P002.0798;04409 P002.0783;06477 P002.0799;06879 P002.0785;06517 P002.0800;06918 P002.0787;09233 P002.0801;09416 P002.0789;07656 P002.0802;07957 P002.0791;10484 P002.0803;10802 P002.0793;10538 P002.0804;10833 P002.0795;11541 P002.0805;11696 P002.0797"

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

end EN.Certificate.ReplayDegreeRows.Rows05280
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05296

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01563 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3715121) 67108864, degreeTerms% "01563 1;01565 -1;05314 -1;05755 -1;08362 -1;08498 -1;06517 -1;06918 -1;09233 -1;09416 -1;09912 -1;10146 -1;11131 -1;11356 -1;10538 -1;10833 -1;11541 -1;11696 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01565 P002.0776;05314 P002.0816;05755 P002.0824;06517 P002.0800;06918 P002.0787;08362 P002.0808;08498 P002.0815;09233 P002.0801;09416 P002.0789;09912 P002.0812;10146 P002.0794;10538 P002.0804;10833 P002.0795;11131 P002.0810;11356 P002.0796;11541 P002.0805;11696 P002.0797"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 4), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01563 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (37305) 67108864, degreeTerms% "01563 1;01564 -1;07137 -1;07338 -1;09865 -1;10120 -1;07656 -1;07957 -1;10484 -1;10802 -1;09912 -1;10146 -1;11131 -1;11356 -1;10538 -1;10833 -1;11541 -1;11696 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01564 P002.0776;07137 P002.0811;07338 P002.0790;07656 P002.0802;07957 P002.0791;09865 P002.0809;10120 P002.0792;10484 P002.0803;10802 P002.0793;09912 P002.0812;10146 P002.0794;10538 P002.0804;10833 P002.0795;11131 P002.0810;11356 P002.0796;11541 P002.0805;11696 P002.0797"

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
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05234 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-131777) 8388608, degreeTerms% "05234 1;05240 -1;16307 -1;16973 -1;17089 -1;18561 -1;18159 -1;18889 -1;21992 -1;22615 -1;18310 -1;22284 -1;19235 -1;22854 -1;25699 -1;25924 -1;26239 -1;26920 -1;24179 -1;24241 -1;24813 -1;26463 -1;26548 -1;26659 -1;28204 -1;28968 -1;27576 -1;28390 -1;27891 -1;29059 -1;29178 -1;29322 -1;29466 -1;29635 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05240 R002.0936;16307 R002.0937;16973 R002.0938;17089 R002.0939;18561 R002.0940;18159 R002.0941;18889 R002.0942;21992 R002.0943;22615 R002.0944;18310 R002.0945;22284 R002.0946;19235 R002.0947;22854 R002.0948;25699 R002.0949;25924 R002.0950;26239 R002.0951;26920 R002.0952;24179 R002.0953;24241 R002.0954;24813 R002.0955;26463 R002.0956;26548 R002.0957;26659 R002.0958;28204 R002.0959;28968 R003.0960;27576 R003.0961;28390 R003.0962;27891 R003.0963;29059 R003.0964;29178 R003.0965;29322 R003.0966;29466 R003.0967;29635 R003.0968"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05234 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (191837) 8388608, degreeTerms% "05234 1;05239 -1;16442 -1;16973 -1;18409 -1;18561 -1;18473 -1;18889 -1;22550 -1;22615 -1;22118 -1;22284 -1;22766 -1;22854 -1;25868 -1;25924 -1;26842 -1;26920 -1;22230 -1;24241 -1;25788 -1;26463 -1;26111 -1;26659 -1;28922 -1;28968 -1;28324 -1;28390 -1;29016 -1;29059 -1;29244 -1;29322 -1;29544 -1;29635 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05239 R002.0936;16442 R003.0969;16973 R002.0938;18409 R003.0970;18561 R002.0940;18473 R003.0971;18889 R002.0942;22550 R003.0972;22615 R002.0944;22118 R003.0973;22284 R002.0946;22766 R003.0974;22854 R002.0948;25868 R003.0975;25924 R002.0950;26842 R003.0976;26920 R002.0952;22230 R003.0977;24241 R002.0954;25788 R003.0978;26463 R002.0956;26111 R003.0979;26659 R002.0958;28922 R003.0980;28968 R003.0960;28324 R003.0981;28390 R003.0962;29016 R003.0982;29059 R003.0964;29244 R003.0983;29322 R003.0966;29544 R003.0984;29635 R003.0968"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05234 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-3439775) 67108864, degreeTerms% "05234 1;05238 -1;16882 -1;17089 -1;18409 -1;18561 -1;21861 -1;21992 -1;22550 -1;22615 -1;19064 -1;19235 -1;22766 -1;22854 -1;26173 -1;26239 -1;26842 -1;26920 -1;24655 -1;24813 -1;25788 -1;26463 -1;28138 -1;28204 -1;28922 -1;28968 -1;27825 -1;27891 -1;29016 -1;29059 -1;29388 -1;29466 -1;29544 -1;29635 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05238 R002.0936;16882 R003.0985;17089 R002.0939;18409 R003.0970;18561 R002.0940;21861 R003.0986;21992 R002.0943;22550 R003.0972;22615 R002.0944;19064 R003.0987;19235 R002.0947;22766 R003.0974;22854 R002.0948;26173 R003.0988;26239 R002.0951;26842 R003.0976;26920 R002.0952;24655 R003.0989;24813 R002.0955;25788 R003.0978;26463 R002.0956;28138 R003.0990;28204 R002.0959;28922 R003.0980;28968 R003.0960;27825 R003.0991;27891 R003.0963;29016 R003.0982;29059 R003.0964;29388 R003.0992;29466 R003.0967;29544 R003.0984;29635 R003.0968"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05234 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-19785) 4194304, degreeTerms% "05234 1;05237 -1;17945 -1;18159 -1;18473 -1;18889 -1;21861 -1;21992 -1;22550 -1;22615 -1;25671 -1;25699 -1;25868 -1;25924 -1;26173 -1;26239 -1;26842 -1;26920 -1;25986 -1;26548 -1;26111 -1;26659 -1;28138 -1;28204 -1;28922 -1;28968 -1;29112 -1;29178 -1;29244 -1;29322 -1;29388 -1;29466 -1;29544 -1;29635 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05237 R002.0936;17945 R003.0993;18159 R002.0941;18473 R003.0971;18889 R002.0942;21861 R003.0986;21992 R002.0943;22550 R003.0972;22615 R002.0944;25671 R003.0994;25699 R002.0949;25868 R003.0975;25924 R002.0950;26173 R003.0988;26239 R002.0951;26842 R003.0976;26920 R002.0952;25986 R003.0995;26548 R002.0957;26111 R003.0979;26659 R002.0958;28138 R003.0990;28204 R002.0959;28922 R003.0980;28968 R003.0960;29112 R003.0996;29178 R003.0965;29244 R003.0983;29322 R003.0966;29388 R003.0992;29466 R003.0967;29544 R003.0984;29635 R003.0968"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05234 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (611517) 67108864, degreeTerms% "05234 1;05236 -1;18129 -1;18310 -1;22118 -1;22284 -1;19064 -1;19235 -1;22766 -1;22854 -1;25671 -1;25699 -1;25868 -1;25924 -1;26173 -1;26239 -1;26842 -1;26920 -1;27521 -1;27576 -1;28324 -1;28390 -1;27825 -1;27891 -1;29016 -1;29059 -1;29112 -1;29178 -1;29244 -1;29322 -1;29388 -1;29466 -1;29544 -1;29635 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05236 R002.0936;18129 R003.0997;18310 R002.0945;22118 R003.0973;22284 R002.0946;19064 R003.0987;19235 R002.0947;22766 R003.0974;22854 R002.0948;25671 R003.0994;25699 R002.0949;25868 R003.0975;25924 R002.0950;26173 R003.0988;26239 R002.0951;26842 R003.0976;26920 R002.0952;27521 R003.0998;27576 R003.0961;28324 R003.0981;28390 R003.0962;27825 R003.0991;27891 R003.0963;29016 R003.0982;29059 R003.0964;29112 R003.0996;29178 R003.0965;29244 R003.0983;29322 R003.0966;29388 R003.0992;29466 R003.0967;29544 R003.0984;29635 R003.0968"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05234 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (243875) 16777216, degreeTerms% "05234 1;05235 -1;21825 -1;24179 -1;22230 -1;24241 -1;24655 -1;24813 -1;25788 -1;26463 -1;25986 -1;26548 -1;26111 -1;26659 -1;28138 -1;28204 -1;28922 -1;28968 -1;27521 -1;27576 -1;28324 -1;28390 -1;27825 -1;27891 -1;29016 -1;29059 -1;29112 -1;29178 -1;29244 -1;29322 -1;29388 -1;29466 -1;29544 -1;29635 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05235 R002.0936;21825 R003.0999;24179 R002.0953;22230 R003.0977;24241 R002.0954;24655 R003.0989;24813 R002.0955;25788 R003.0978;26463 R002.0956;25986 R003.0995;26548 R002.0957;26111 R003.0979;26659 R002.0958;28138 R003.0990;28204 R002.0959;28922 R003.0980;28968 R003.0960;27521 R003.0998;27576 R003.0961;28324 R003.0981;28390 R003.0962;27825 R003.0991;27891 R003.0963;29016 R003.0982;29059 R003.0964;29112 R003.0996;29178 R003.0965;29244 R003.0983;29322 R003.0966;29388 R003.0992;29466 R003.0967;29544 R003.0984;29635 R003.0968"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00647 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-105193) 8388608, degreeTerms% "00647 1;00652 -1;01596 -1;02880 -1;01816 -1;03406 -1;03017 -1;03580 -1;03488 -1;03742 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00652 P001.0478;01596 P002.0768;01816 P002.0769;02880 P002.0821;03406 P002.0771;03017 P002.0829;03488 P002.0773;03580 P002.0822;03742 P002.0775"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00647 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-4869863) 67108864, degreeTerms% "00647 1;00649 -1;02063 -1;02880 -1;02874 -1;03406 -1;03123 -1;03580 -1;03573 -1;03742 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00649 P001.0478;02063 P002.0780;02874 P002.0817;02880 P002.0821;03406 P002.0771;03123 P002.0781;03573 P002.0813;03580 P002.0822;03742 P002.0775"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00647 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2775693) 33554432, degreeTerms% "00647 1;00656 -1;01591 -1;01816 -1;02874 -1;03406 -1;03008 -1;03488 -1;03573 -1;03742 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00656 P001.0478;01591 P002.0776;01816 P002.0769;02874 P002.0817;03406 P002.0771;03008 P002.0820;03488 P002.0773;03573 P002.0813;03742 P002.0775"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (1, 2), #[0, 1, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00647 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2190635) 67108864, degreeTerms% "00647 1;00648 -1;02268 -1;03017 -1;03123 -1;03580 -1;03008 -1;03488 -1;03573 -1;03742 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00648 P001.0478;02268 P002.0814;03008 P002.0820;03017 P002.0829;03488 P002.0773;03123 P002.0781;03573 P002.0813;03580 P002.0822;03742 P002.0775"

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
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02055 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1195163) 67108864, degreeTerms% "02055 1;02058 -1;05247 -1;06415 -1;07514 -1;08919 -1;08668 -1;09189 -1;12028 -1;12147 -1;09882 -1;12654 -1;11020 -1;13423 -1;13469 -1;13672 -1;13975 -1;14251 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02058 P003.0966;05247 P003.0991;06415 P003.0969;07514 P003.0984;08919 P003.0970;08668 P003.0992;09189 P003.0973;12028 P003.0986;12147 P003.0974;09882 P003.0993;12654 P003.0977;11020 P003.0988;13423 P003.1000;13469 P003.0994;13672 P003.0981;13975 P003.0990;14251 P003.0982"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02055 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-992427) 33554432, degreeTerms% "02055 1;02063 -1;04569 -1;06415 -1;06414 -1;08919 -1;06665 -1;09189 -1;09187 -1;12147 -1;12381 -1;12654 -1;12653 -1;13423 -1;12883 -1;13672 -1;13670 -1;14251 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02063 P003.0966;04569 P003.0967;06414 P003.0968;06415 P003.0969;08919 P003.0970;06665 P003.0971;09187 P003.0972;09189 P003.0973;12147 P003.0974;12381 P003.0975;12653 P003.0999;12654 P003.0977;13423 P003.1000;12883 P003.0979;13670 P003.0980;13672 P003.0981;14251 P003.0982"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02055 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3402747) 67108864, degreeTerms% "02055 1;02059 -1;05245 -1;07514 -1;06414 -1;08919 -1;08666 -1;12028 -1;09187 -1;12147 -1;09881 -1;11020 -1;12653 -1;13423 -1;13467 -1;13975 -1;13670 -1;14251 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02059 P003.0966;05245 P003.0983;06414 P003.0968;07514 P003.0984;08919 P003.0970;08666 P003.0985;09187 P003.0972;12028 P003.0986;12147 P003.0974;09881 P003.0987;12653 P003.0999;11020 P003.0988;13423 P003.1000;13467 P003.0989;13670 P003.0980;13975 P003.0990;14251 P003.0982"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02055 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2490201) 67108864, degreeTerms% "02055 1;02057 -1;05831 -1;08668 -1;06665 -1;09189 -1;08666 -1;12028 -1;09187 -1;12147 -1;12755 -1;13469 -1;12883 -1;13672 -1;13467 -1;13975 -1;13670 -1;14251 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02057 P003.0966;05831 P003.0995;06665 P003.0971;08666 P003.0985;09187 P003.0972;08668 P003.0992;09189 P003.0973;12028 P003.0986;12147 P003.0974;12755 P003.0996;12883 P003.0979;13467 P003.0989;13670 P003.0980;13469 P003.0994;13672 P003.0981;13975 P003.0990;14251 P003.0982"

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

end EN.Certificate.ReplayDegreeRows.Rows05296
end
