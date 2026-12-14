module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import ENReplay.DegreeTransfer.P001
public import ENReplay.DegreeTransfer.P002
public import ENReplay.DegreeTransfer.P003
public import ENReplay.DegreeTransfer.P005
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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part005
public import EN.Certificate.ReplayCatalogueKeys.Size6Part006
public import EN.Certificate.ReplayCatalogueKeys.Size6Part007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P005
public import ENReplay.Keys.P010
public import ENReplay.Keys.P011
public import ENReplay.Keys.P012
public import ENReplay.Keys.P013
public import ENReplay.Keys.P014
public import ENReplay.Keys.P016
public import ENReplay.Keys.P017
public import ENReplay.Keys.P018
public import ENReplay.Keys.P019
public import ENReplay.Keys.P022
public import ENReplay.Keys.P023
public import ENReplay.Keys.P024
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
public import EN.Certificate.ReplayMin.Minimum3
public import EN.Certificate.ReplayMin.Minimum4
public import EN.Certificate.ReplayCatalogueKeys.Size4Part000
public import EN.Certificate.ReplayCatalogueKeys.Size4Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part001
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCompact.Counts3Part000
public import EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015
public import ENReplay.Keys.P001
public import ENReplay.Keys.P002
public import ENReplay.Keys.P003
public import ENReplay.Keys.P004
public import ENReplay.Keys.P006
public import ENReplay.Keys.P007
public import EN.Certificate.ReplayCatalogueKeys.Size6Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059
public import ENReplay.Keys.P009
public import ENReplay.Keys.P020
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part004
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695
public import ENReplay.Keys.P015
public import ENReplay.Keys.P021
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P049

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows05184

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01904 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (1957491) 67108864, degreeTerms% "01904 1;01906 -1;05198 -1;06303 -1;07213 -1;08765 -1;08574 -1;09128 -1;11967 -1;12064 -1;09606 -1;12570 -1;10049 -1;12738 -1;12820 -1;12987 -1;13129 -1;13346 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01906 P002.0921;05198 P002.0956;06303 P002.0926;07213 P002.0940;08765 P002.0927;08574 P002.0948;09128 P002.0928;11967 R002.0932;12064 P002.0929;09606 P003.0962;12570 P002.0954;10049 P002.0944;12738 P002.0958;12820 P003.0961;12987 P002.0936;13129 P002.0959;13346 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01904 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1475125) 33554432, degreeTerms% "01904 1;01914 -1;04517 -1;06303 -1;06140 -1;08765 -1;06301 -1;09128 -1;08763 -1;12064 -1;12288 -1;12570 -1;12435 -1;12738 -1;12568 -1;12987 -1;12737 -1;13346 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01914 P002.0921;04517 P002.0922;06140 P002.0923;06301 P002.0924;08763 P002.0925;06303 P002.0926;08765 P002.0927;09128 P002.0928;12064 P002.0929;12288 P002.0930;12435 P002.0931;12568 P002.0953;12737 P002.0957;12570 P002.0954;12738 P002.0958;12987 P002.0936;13346 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01904 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1204833) 33554432, degreeTerms% "01904 1;01910 -1;04837 -1;07213 -1;06140 -1;08765 -1;07210 -1;11967 -1;08763 -1;12064 -1;07278 -1;10049 -1;12435 -1;12738 -1;10045 -1;13129 -1;12737 -1;13346 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01910 P002.0921;04837 P002.0938;06140 P002.0923;07210 R002.0933;08763 P002.0925;07213 P002.0940;08765 P002.0927;11967 R002.0932;12064 P002.0929;07278 P002.0942;12435 P002.0931;10045 P002.0943;12737 P002.0957;10049 P002.0944;12738 P002.0958;13129 P002.0959;13346 P002.0937"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01904 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-7530601) 33554432, degreeTerms% "01904 1;01907 -1;05195 -1;08574 -1;06301 -1;09128 -1;07210 -1;11967 -1;08763 -1;12064 -1;09601 -1;12820 -1;12568 -1;12987 -1;10045 -1;13129 -1;12737 -1;13346 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01907 P002.0921;05195 P002.0947;06301 P002.0924;07210 R002.0933;08763 P002.0925;08574 P002.0948;09128 P002.0928;11967 R002.0932;12064 P002.0929;09601 P003.0960;12568 P002.0953;10045 P002.0943;12737 P002.0957;12820 P003.0961;12987 P002.0936;13129 P002.0959;13346 P002.0937"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01904 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-84805) 67108864, degreeTerms% "01904 1;01905 -1;05971 -1;09606 -1;12288 -1;12570 -1;07278 -1;10049 -1;12435 -1;12738 -1;09601 -1;12820 -1;12568 -1;12987 -1;10045 -1;13129 -1;12737 -1;13346 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01905 P002.0921;05971 P002.0951;12288 P002.0930;07278 P002.0942;12435 P002.0931;09601 P003.0960;12568 P002.0953;10045 P002.0943;12737 P002.0957;09606 P003.0962;12570 P002.0954;10049 P002.0944;12738 P002.0958;12820 P003.0961;12987 P002.0936;13129 P002.0959;13346 P002.0937"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05192 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-147217) 16777216, degreeTerms% "05192 1;05198 -1;16301 -1;16966 -1;17055 -1;18551 -1;18149 -1;18882 -1;21982 -1;22605 -1;18249 -1;22223 -1;19097 -1;22808 -1;25694 -1;25917 -1;26060 -1;26836 -1;24153 -1;24221 -1;24753 -1;26438 -1;26506 -1;26616 -1;28132 -1;28253 -1;27443 -1;28310 -1;27756 -1;28430 -1;28530 -1;28651 -1;28772 -1;28916 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05198 R002.0854;16301 R002.0855;16966 R002.0856;17055 R002.0857;18551 R002.0858;18149 R002.0859;18882 R002.0860;21982 R002.0861;22605 R002.0862;18249 R002.0863;22223 R002.0864;19097 R002.0865;22808 R002.0866;25694 R002.0867;25917 R002.0868;26060 R002.0869;26836 R002.0870;24153 R002.0871;24221 R002.0872;24753 R002.0873;26438 R002.0874;26506 R002.0875;26616 R002.0876;28132 R002.0877;28253 R002.0878;27443 R002.0879;28310 R002.0934;27756 R002.0881;28430 R002.0882;28530 R002.0883;28651 R002.0884;28772 R002.0885;28916 R002.0886"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05192 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-80289) 67108864, degreeTerms% "05192 1;05197 -1;16421 -1;16966 -1;18400 -1;18551 -1;18446 -1;18882 -1;22538 -1;22605 -1;22075 -1;22223 -1;22707 -1;22808 -1;25861 -1;25917 -1;26770 -1;26836 -1;22160 -1;24221 -1;25755 -1;26438 -1;26078 -1;26616 -1;28187 -1;28253 -1;28279 -1;28310 -1;28364 -1;28430 -1;28585 -1;28651 -1;28838 -1;28916 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05197 R002.0854;16421 R002.0887;16966 R002.0856;18400 R002.0928;18551 R002.0858;18446 R002.0889;18882 R002.0860;22538 R002.0929;22605 R002.0862;22075 R002.0891;22223 R002.0864;22707 R002.0892;22808 R002.0866;25861 R002.0920;25917 R002.0868;26770 R002.0894;26836 R002.0870;22160 R002.0895;24221 R002.0872;25755 R002.0896;26438 R002.0874;26078 R002.0897;26616 R002.0876;28187 R002.0898;28253 R002.0878;28279 R002.0935;28310 R002.0934;28364 R002.0900;28430 R002.0882;28585 R002.0901;28651 R002.0884;28838 R002.0902;28916 R002.0886"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05192 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-13017) 4194304, degreeTerms% "05192 1;05196 -1;16721 -1;17055 -1;18400 -1;18551 -1;21848 -1;21982 -1;22538 -1;22605 -1;18960 -1;19097 -1;22707 -1;22808 -1;26026 -1;26060 -1;26770 -1;26836 -1;24515 -1;24753 -1;25755 -1;26438 -1;28098 -1;28132 -1;28187 -1;28253 -1;27507 -1;27756 -1;28364 -1;28430 -1;28706 -1;28772 -1;28838 -1;28916 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05196 R002.0854;16721 R002.0903;17055 R002.0857;18400 R002.0928;18551 R002.0858;21848 R002.0904;21982 R002.0861;22538 R002.0929;22605 R002.0862;18960 R002.0905;19097 R002.0865;22707 R002.0892;22808 R002.0866;26026 R002.0906;26060 R002.0869;26770 R002.0894;26836 R002.0870;24515 R002.0907;24753 R002.0873;25755 R002.0896;26438 R002.0874;28098 R002.0908;28132 R002.0877;28187 R002.0898;28253 R002.0878;27507 R002.0909;27756 R002.0881;28364 R002.0900;28430 R002.0882;28706 R002.0910;28772 R002.0885;28838 R002.0902;28916 R002.0886"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05192 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-9165389) 67108864, degreeTerms% "05192 1;05195 -1;17941 -1;18149 -1;18446 -1;18882 -1;21848 -1;21982 -1;22538 -1;22605 -1;25632 -1;25694 -1;25861 -1;25917 -1;26026 -1;26060 -1;26770 -1;26836 -1;25964 -1;26506 -1;26078 -1;26616 -1;28098 -1;28132 -1;28187 -1;28253 -1;28475 -1;28530 -1;28585 -1;28651 -1;28706 -1;28772 -1;28838 -1;28916 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05195 R002.0854;17941 R002.0911;18149 R002.0859;18446 R002.0889;18882 R002.0860;21848 R002.0904;21982 R002.0861;22538 R002.0929;22605 R002.0862;25632 R002.0927;25694 R002.0867;25861 R002.0920;25917 R002.0868;26026 R002.0906;26060 R002.0869;26770 R002.0894;26836 R002.0870;25964 R002.0913;26506 R002.0875;26078 R002.0897;26616 R002.0876;28098 R002.0908;28132 R002.0877;28187 R002.0898;28253 R002.0878;28475 R002.0914;28530 R002.0883;28585 R002.0901;28651 R002.0884;28706 R002.0910;28772 R002.0885;28838 R002.0902;28916 R002.0886"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05192 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1490995) 33554432, degreeTerms% "05192 1;05194 -1;18009 -1;18249 -1;22075 -1;22223 -1;18960 -1;19097 -1;22707 -1;22808 -1;25632 -1;25694 -1;25861 -1;25917 -1;26026 -1;26060 -1;26770 -1;26836 -1;27417 -1;27443 -1;28279 -1;28310 -1;27507 -1;27756 -1;28364 -1;28430 -1;28475 -1;28530 -1;28585 -1;28651 -1;28706 -1;28772 -1;28838 -1;28916 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05194 R002.0854;18009 R002.0915;18249 R002.0863;22075 R002.0891;22223 R002.0864;18960 R002.0905;19097 R002.0865;22707 R002.0892;22808 R002.0866;25632 R002.0927;25694 R002.0867;25861 R002.0920;25917 R002.0868;26026 R002.0906;26060 R002.0869;26770 R002.0894;26836 R002.0870;27417 R002.0922;27443 R002.0879;28279 R002.0935;28310 R002.0934;27507 R002.0909;27756 R002.0881;28364 R002.0900;28430 R002.0882;28475 R002.0914;28530 R002.0883;28585 R002.0901;28651 R002.0884;28706 R002.0910;28772 R002.0885;28838 R002.0902;28916 R002.0886"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05192 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (255825) 33554432, degreeTerms% "05192 1;05193 -1;21792 -1;24153 -1;22160 -1;24221 -1;24515 -1;24753 -1;25755 -1;26438 -1;25964 -1;26506 -1;26078 -1;26616 -1;28098 -1;28132 -1;28187 -1;28253 -1;27417 -1;27443 -1;28279 -1;28310 -1;27507 -1;27756 -1;28364 -1;28430 -1;28475 -1;28530 -1;28585 -1;28651 -1;28706 -1;28772 -1;28838 -1;28916 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05193 R002.0854;21792 R002.0917;24153 R002.0871;22160 R002.0895;24221 R002.0872;24515 R002.0907;24753 R002.0873;25755 R002.0896;26438 R002.0874;25964 R002.0913;26506 R002.0875;26078 R002.0897;26616 R002.0876;28098 R002.0908;28132 R002.0877;28187 R002.0898;28253 R002.0878;27417 R002.0922;27443 R002.0879;28279 R002.0935;28310 R002.0934;27507 R002.0909;27756 R002.0881;28364 R002.0900;28430 R002.0882;28475 R002.0914;28530 R002.0883;28585 R002.0901;28651 R002.0884;28706 R002.0910;28772 R002.0885;28838 R002.0902;28916 R002.0886"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01920 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-622603) 33554432, degreeTerms% "01920 1;01922 -1;05205 -1;06331 -1;07187 -1;08786 -1;08586 -1;09139 -1;11972 -1;12074 -1;09598 -1;12585 -1;09979 -1;12733 -1;12775 -1;12993 -1;13084 -1;13352 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01922 P002.0921;05205 P002.0956;06331 P002.0926;07187 P002.0940;08786 P002.0927;08586 P002.0948;09139 P002.0928;11972 R002.0932;12074 P002.0929;09598 P002.0952;12585 P002.0954;09979 P002.0944;12733 P002.0935;12775 P002.0950;12993 P002.0936;13084 P002.0945;13352 P002.0937"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01920 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-870879) 67108864, degreeTerms% "01920 1;01934 -1;04528 -1;06331 -1;06146 -1;08786 -1;06308 -1;09139 -1;08770 -1;12074 -1;12310 -1;12585 -1;12366 -1;12733 -1;12539 -1;12993 -1;12640 -1;13352 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01934 P002.0921;04528 P002.0922;06146 P002.0923;06308 P002.0924;08770 P002.0925;06331 P002.0926;08786 P002.0927;09139 P002.0928;12074 P002.0929;12310 P002.0955;12366 P002.0931;12539 P003.0963;12640 P002.0933;12585 P002.0954;12733 P002.0935;12993 P002.0936;13352 P002.0937"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01920 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (635279) 33554432, degreeTerms% "01920 1;01929 -1;04805 -1;07187 -1;06146 -1;08786 -1;07124 -1;11972 -1;08770 -1;12074 -1;07236 -1;09979 -1;12366 -1;12733 -1;09849 -1;13084 -1;12640 -1;13352 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01929 P002.0921;04805 P002.0938;06146 P002.0923;07124 R002.0933;08770 P002.0925;07187 P002.0940;08786 P002.0927;11972 R002.0932;12074 P002.0929;07236 P002.0942;12366 P002.0931;09849 P002.0943;12640 P002.0933;09979 P002.0944;12733 P002.0935;13084 P002.0945;13352 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01920 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3968919) 33554432, degreeTerms% "01920 1;01925 -1;05097 -1;08586 -1;06308 -1;09139 -1;07124 -1;11972 -1;08770 -1;12074 -1;09528 -1;12775 -1;12539 -1;12993 -1;09849 -1;13084 -1;12640 -1;13352 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01925 P002.0921;05097 P002.0947;06308 P002.0924;07124 R002.0933;08770 P002.0925;08586 P002.0948;09139 P002.0928;11972 R002.0932;12074 P002.0929;09528 P003.0960;12539 P003.0963;09849 P002.0943;12640 P002.0933;12775 P002.0950;12993 P002.0936;13084 P002.0945;13352 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (0, 4), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01920 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (629081) 33554432, degreeTerms% "01920 1;01921 -1;05983 -1;09598 -1;12310 -1;12585 -1;07236 -1;09979 -1;12366 -1;12733 -1;09528 -1;12775 -1;12539 -1;12993 -1;09849 -1;13084 -1;12640 -1;13352 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01921 P002.0921;05983 P002.0951;12310 P002.0955;07236 P002.0942;12366 P002.0931;09528 P003.0960;12539 P003.0963;09849 P002.0943;12640 P002.0933;09598 P002.0952;12585 P002.0954;09979 P002.0944;12733 P002.0935;12775 P002.0950;12993 P002.0936;13084 P002.0945;13352 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05184
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05200

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05199 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1154409) 33554432, degreeTerms% "05199 1;05205 -1;16302 -1;16967 -1;17054 -1;18553 -1;18150 -1;18883 -1;21983 -1;22607 -1;18247 -1;22218 -1;19094 -1;22802 -1;25689 -1;25918 -1;26059 -1;26837 -1;24157 -1;24224 -1;24751 -1;26442 -1;26513 -1;26623 -1;28133 -1;28254 -1;27442 -1;28311 -1;27755 -1;28431 -1;28531 -1;28652 -1;28773 -1;28917 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05205 R002.0854;16302 R002.0855;16967 R002.0856;17054 R002.0857;18553 R002.0858;18150 R002.0859;18883 R002.0860;21983 R002.0861;22607 R002.0862;18247 R002.0863;22218 R002.0864;19094 R002.0865;22802 R002.0866;25689 R002.0867;25918 R002.0868;26059 R002.0869;26837 R002.0870;24157 R002.0871;24224 R002.0872;24751 R002.0873;26442 R002.0874;26513 R002.0875;26623 R002.0876;28133 R002.0877;28254 R002.0878;27442 R002.0879;28311 R002.0880;27755 R002.0881;28431 R002.0882;28531 R002.0883;28652 R002.0884;28773 R002.0885;28917 R002.0886"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05199 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1848687) 67108864, degreeTerms% "05199 1;05204 -1;16426 -1;16967 -1;18402 -1;18553 -1;18450 -1;18883 -1;22540 -1;22607 -1;22073 -1;22218 -1;22704 -1;22802 -1;25863 -1;25918 -1;26771 -1;26837 -1;22165 -1;24224 -1;25760 -1;26442 -1;26083 -1;26623 -1;28188 -1;28254 -1;28280 -1;28311 -1;28365 -1;28431 -1;28586 -1;28652 -1;28839 -1;28917 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05204 R002.0854;16426 R002.0887;16967 R002.0856;18402 R002.0928;18553 R002.0858;18450 R002.0889;18883 R002.0860;22540 R002.0929;22607 R002.0862;22073 R002.0891;22218 R002.0864;22704 R002.0892;22802 R002.0866;25863 R002.0920;25918 R002.0868;26771 R002.0894;26837 R002.0870;22165 R002.0895;24224 R002.0872;25760 R002.0896;26442 R002.0874;26083 R002.0897;26623 R002.0876;28188 R002.0898;28254 R002.0878;28280 R002.0899;28311 R002.0880;28365 R002.0900;28431 R002.0882;28586 R002.0901;28652 R002.0884;28839 R002.0902;28917 R002.0886"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05199 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (1007557) 67108864, degreeTerms% "05199 1;05203 -1;16711 -1;17054 -1;18402 -1;18553 -1;21849 -1;21983 -1;22540 -1;22607 -1;18959 -1;19094 -1;22704 -1;22802 -1;26020 -1;26059 -1;26771 -1;26837 -1;24505 -1;24751 -1;25760 -1;26442 -1;28099 -1;28133 -1;28188 -1;28254 -1;27493 -1;27755 -1;28365 -1;28431 -1;28707 -1;28773 -1;28839 -1;28917 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05203 R002.0854;16711 R002.0903;17054 R002.0857;18402 R002.0928;18553 R002.0858;21849 R002.0904;21983 R002.0861;22540 R002.0929;22607 R002.0862;18959 R002.0905;19094 R002.0865;22704 R002.0892;22802 R002.0866;26020 R002.0906;26059 R002.0869;26771 R002.0894;26837 R002.0870;24505 R002.0907;24751 R002.0873;25760 R002.0896;26442 R002.0874;28099 R002.0908;28133 R002.0877;28188 R002.0898;28254 R002.0878;27493 R002.0909;27755 R002.0881;28365 R002.0900;28431 R002.0882;28707 R002.0910;28773 R002.0885;28839 R002.0902;28917 R002.0886"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05199 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-233671) 8388608, degreeTerms% "05199 1;05202 -1;17934 -1;18150 -1;18450 -1;18883 -1;21849 -1;21983 -1;22540 -1;22607 -1;25634 -1;25689 -1;25863 -1;25918 -1;26020 -1;26059 -1;26771 -1;26837 -1;25967 -1;26513 -1;26083 -1;26623 -1;28099 -1;28133 -1;28188 -1;28254 -1;28476 -1;28531 -1;28586 -1;28652 -1;28707 -1;28773 -1;28839 -1;28917 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05202 R002.0854;17934 R002.0930;18150 R002.0859;18450 R002.0889;18883 R002.0860;21849 R002.0904;21983 R002.0861;22540 R002.0929;22607 R002.0862;25634 R002.0927;25689 R002.0867;25863 R002.0920;25918 R002.0868;26020 R002.0906;26059 R002.0869;26771 R002.0894;26837 R002.0870;25967 R002.0931;26513 R002.0875;26083 R002.0897;26623 R002.0876;28099 R002.0908;28133 R002.0877;28188 R002.0898;28254 R002.0878;28476 R002.0914;28531 R002.0883;28586 R002.0901;28652 R002.0884;28707 R002.0910;28773 R002.0885;28839 R002.0902;28917 R002.0886"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05199 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (347235) 16777216, degreeTerms% "05199 1;05201 -1;18012 -1;18247 -1;22073 -1;22218 -1;18959 -1;19094 -1;22704 -1;22802 -1;25634 -1;25689 -1;25863 -1;25918 -1;26020 -1;26059 -1;26771 -1;26837 -1;27413 -1;27442 -1;28280 -1;28311 -1;27493 -1;27755 -1;28365 -1;28431 -1;28476 -1;28531 -1;28586 -1;28652 -1;28707 -1;28773 -1;28839 -1;28917 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05201 R002.0854;18012 R002.0915;18247 R002.0863;22073 R002.0891;22218 R002.0864;18959 R002.0905;19094 R002.0865;22704 R002.0892;22802 R002.0866;25634 R002.0927;25689 R002.0867;25863 R002.0920;25918 R002.0868;26020 R002.0906;26059 R002.0869;26771 R002.0894;26837 R002.0870;27413 R002.0922;27442 R002.0879;28280 R002.0899;28311 R002.0880;27493 R002.0909;27755 R002.0881;28365 R002.0900;28431 R002.0882;28476 R002.0914;28531 R002.0883;28586 R002.0901;28652 R002.0884;28707 R002.0910;28773 R002.0885;28839 R002.0902;28917 R002.0886"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (1, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05199 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (2477) 1048576, degreeTerms% "05199 1;05200 -1;21796 -1;24157 -1;22165 -1;24224 -1;24505 -1;24751 -1;25760 -1;26442 -1;25967 -1;26513 -1;26083 -1;26623 -1;28099 -1;28133 -1;28188 -1;28254 -1;27413 -1;27442 -1;28280 -1;28311 -1;27493 -1;27755 -1;28365 -1;28431 -1;28476 -1;28531 -1;28586 -1;28652 -1;28707 -1;28773 -1;28839 -1;28917 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05200 R002.0854;21796 R002.0917;24157 R002.0871;22165 R002.0895;24224 R002.0872;24505 R002.0907;24751 R002.0873;25760 R002.0896;26442 R002.0874;25967 R002.0931;26513 R002.0875;26083 R002.0897;26623 R002.0876;28099 R002.0908;28133 R002.0877;28188 R002.0898;28254 R002.0878;27413 R002.0922;27442 R002.0879;28280 R002.0899;28311 R002.0880;27493 R002.0909;27755 R002.0881;28365 R002.0900;28431 R002.0882;28476 R002.0914;28531 R002.0883;28586 R002.0901;28652 R002.0884;28707 R002.0910;28773 R002.0885;28839 R002.0902;28917 R002.0886"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00075 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1270765) 67108864, degreeTerms% "00075 1;00076 -1;00462 -1;00601 -1;00588 -1;00684 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00076 P001.0443;00462 P001.0483;00588 P001.0482;00601 P001.0479;00684 P001.0602"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00075 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-447331) 16777216, degreeTerms% "00075 1;00079 -1;00292 -1;00601 -1;00531 -1;00684 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00079 P001.0443;00292 P001.0477;00531 P001.0604;00601 P001.0479;00684 P001.0602"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 1 ⟨7, (0, 1), (0, 1), #[0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00075 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2633757) 67108864, degreeTerms% "00075 1;00085 -1;00282 -1;00588 -1;00531 -1;00684 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00085 P001.0443;00282 P001.0481;00531 P001.0604;00588 P001.0482;00684 P001.0602"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size3Mask00007.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00274 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-166289) 33554432, degreeTerms% "00274 1;00277 -1;01173 -1;02729 -1;01531 -1;02931 -1;02035 -1;03093 -1;02280 -1;03339 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00277 P001.0481;01173 P001.0535;01531 P001.0525;02035 P001.0532;02280 P002.0685;02729 P001.0536;02931 P001.0529;03093 P001.0534;03339 P001.0530"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00274 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-7503) 2097152, degreeTerms% "00274 1;00275 -1;01971 -1;02729 -1;02424 -1;02931 -1;02556 -1;03093 -1;02789 -1;03339 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00275 P001.0481;01971 P001.0537;02424 P003.0965;02556 P001.0573;02789 P001.0528;02729 P001.0536;02931 P001.0529;03093 P001.0534;03339 P001.0530"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00274 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-62035) 2097152, degreeTerms% "00274 1;00293 -1;00881 -1;01531 -1;02424 -1;02931 -1;01450 -1;02280 -1;02789 -1;03339 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00293 P001.0481;00881 P001.0566;01450 P002.0684;01531 P001.0525;02280 P002.0685;02424 P003.0965;02789 P001.0528;02931 P001.0529;03339 P001.0530"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (0, 1), (0, 1), #[0, 0, 1, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00274 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-505217) 67108864, degreeTerms% "00274 1;00283 -1;01112 -1;02035 -1;02556 -1;03093 -1;01450 -1;02280 -1;02789 -1;03339 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00283 P001.0481;01112 P001.0572;01450 P002.0684;02035 P001.0532;02280 P002.0685;02556 P001.0573;02789 P001.0528;03093 P001.0534;03339 P001.0530"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01957 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-610889) 33554432, degreeTerms% "01957 1;01959 -1;05212 -1;06401 -1;07160 -1;08870 -1;08620 -1;09158 -1;11984 -1;12103 -1;09579 -1;12571 -1;09951 -1;12715 -1;12748 -1;13006 -1;13057 -1;13365 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01959 P002.0921;05212 P002.0956;06401 P002.0926;07160 P002.0940;08870 P002.0927;08620 P002.0948;09158 P002.0928;11984 R002.0932;12103 P002.0929;09579 P002.0952;12571 P002.0934;09951 P002.0944;12715 P002.0935;12748 P002.0950;13006 P002.0936;13057 P002.0945;13365 P002.0937"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01957 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (775) 2097152, degreeTerms% "01957 1;01971 -1;04540 -1;06401 -1;06165 -1;08870 -1;06336 -1;09158 -1;08805 -1;12103 -1;12287 -1;12571 -1;12336 -1;12715 -1;12517 -1;13006 -1;12587 -1;13365 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01971 P002.0921;04540 P002.0922;06165 P002.0923;06336 P002.0924;08805 P002.0925;06401 P002.0926;08870 P002.0927;09158 P002.0928;12103 P002.0929;12287 P002.0955;12336 P002.0931;12517 P003.0963;12587 P002.0933;12571 P002.0934;12715 P002.0935;13006 P002.0936;13365 P002.0937"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01957 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (337181) 67108864, degreeTerms% "01957 1;01966 -1;04785 -1;07160 -1;06165 -1;08870 -1;07098 -1;11984 -1;08805 -1;12103 -1;07217 -1;09951 -1;12336 -1;12715 -1;09800 -1;13057 -1;12587 -1;13365 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01966 P002.0921;04785 P002.0938;06165 P002.0923;07098 R002.0933;08805 P002.0925;07160 P002.0940;08870 P002.0927;11984 R002.0932;12103 P002.0929;07217 P002.0942;12336 P002.0931;09800 P002.0943;12587 P002.0933;09951 P002.0944;12715 P002.0935;13057 P002.0945;13365 P002.0937"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05200
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05216

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01957 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-264235) 67108864, degreeTerms% "01957 1;01962 -1;05069 -1;08620 -1;06336 -1;09158 -1;07098 -1;11984 -1;08805 -1;12103 -1;09509 -1;12748 -1;12517 -1;13006 -1;09800 -1;13057 -1;12587 -1;13365 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01962 P002.0921;05069 P002.0947;06336 P002.0924;07098 R002.0933;08805 P002.0925;08620 P002.0948;09158 P002.0928;11984 R002.0932;12103 P002.0929;09509 P002.0949;12517 P003.0963;09800 P002.0943;12587 P002.0933;12748 P002.0950;13006 P002.0936;13057 P002.0945;13365 P002.0937"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨185, (1, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01957 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (112977) 67108864, degreeTerms% "01957 1;01958 -1;06027 -1;09579 -1;12287 -1;12571 -1;07217 -1;09951 -1;12336 -1;12715 -1;09509 -1;12748 -1;12517 -1;13006 -1;09800 -1;13057 -1;12587 -1;13365 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01958 P002.0921;06027 P002.0951;12287 P002.0955;07217 P002.0942;12336 P002.0931;09509 P002.0949;12517 P003.0963;09800 P002.0943;12587 P002.0933;09579 P002.0952;12571 P002.0934;09951 P002.0944;12715 P002.0935;12748 P002.0950;13006 P002.0936;13057 P002.0945;13365 P002.0937"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00185.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00450 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-405629) 67108864, degreeTerms% "00450 1;00462 -1;00989 -1;01667 -1;01663 -1;02394 -1;02494 -1;03065 -1;03056 -1;03511 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00462 P001.0481;00989 P001.0523;01663 P001.0524;01667 P001.0525;02394 P001.0526;02494 P001.0527;03056 P001.0528;03065 P001.0570;03511 P001.0530"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00450 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-850171) 33554432, degreeTerms% "00450 1;00453 -1;01177 -1;01667 -1;02208 -1;02394 -1;02732 -1;03065 -1;03265 -1;03511 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00453 P001.0481;01177 P001.0580;01667 P001.0525;02208 P001.0532;02394 P001.0526;02732 P001.0581;03065 P001.0570;03265 P001.0534;03511 P001.0530"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00450 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-473491) 67108864, degreeTerms% "00450 1;00456 -1;01168 -1;01663 -1;02208 -1;02394 -1;02718 -1;03056 -1;03265 -1;03511 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00456 P001.0481;01168 P001.0531;01663 P001.0524;02208 P001.0532;02394 P001.0526;02718 P001.0533;03056 P001.0528;03265 P001.0534;03511 P001.0530"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨15, (1, 2), (1, 2), #[0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00450 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-3059563) 67108864, degreeTerms% "00450 1;00451 -1;02015 -1;02494 -1;02732 -1;03065 -1;02718 -1;03056 -1;03265 -1;03511 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00451 P001.0481;02015 P001.0537;02494 P001.0527;02718 P001.0533;03056 P001.0528;02732 P001.0581;03065 P001.0570;03265 P001.0534;03511 P001.0530"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00015.vertex3 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01163 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-296701) 67108864, degreeTerms% "01163 1;01173 -1;04052 -1;05669 -1;04273 -1;06637 -1;05369 -1;08440 -1;05906 -1;09050 -1;06107 -1;09735 -1;06509 -1;10248 -1;08713 -1;10707 -1;08971 -1;10892 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01173 P002.0680;04052 P002.0681;04273 P002.0653;05369 P002.0669;05906 P002.0655;06107 P002.0677;06509 P002.0657;08713 P002.0671;08971 P002.0659;05669 P002.0682;06637 P002.0661;08440 P002.0673;09050 P002.0663;09735 P002.0679;10248 P002.0687;10707 P002.0675;10892 P002.0667"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01163 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (246275) 33554432, degreeTerms% "01163 1;01164 -1;05211 -1;05669 -1;06192 -1;06637 -1;08298 -1;08440 -1;08840 -1;09050 -1;09576 -1;09735 -1;09667 -1;10248 -1;10374 -1;10707 -1;10657 -1;10892 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01164 P002.0680;05211 P002.0683;06192 R002.0853;05669 P002.0682;06637 P002.0661;08298 P002.0672;08840 P002.0662;08440 P002.0673;09050 P002.0663;09576 P002.0678;09667 P002.0686;09735 P002.0679;10248 P002.0687;10374 P002.0674;10657 P002.0666;10707 P002.0675;10892 P002.0667"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01163 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (105907) 67108864, degreeTerms% "01163 1;01178 -1;03999 -1;04273 -1;06192 -1;06637 -1;05263 -1;05906 -1;08840 -1;09050 -1;05582 -1;06509 -1;09667 -1;10248 -1;08393 -1;08971 -1;10657 -1;10892 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01178 P002.0680;03999 P005.1672;04273 P002.0653;05263 P002.0654;05906 P002.0655;05582 P002.0656;06509 P002.0657;08393 P002.0658;08971 P002.0659;06192 R002.0853;06637 P002.0661;08840 P002.0662;09050 P002.0663;09667 P002.0686;10248 P002.0687;10657 P002.0666;10892 P002.0667"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01163 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-602755) 67108864, degreeTerms% "01163 1;01169 -1;04905 -1;05369 -1;08298 -1;08440 -1;05263 -1;05906 -1;08840 -1;09050 -1;08228 -1;08713 -1;10374 -1;10707 -1;08393 -1;08971 -1;10657 -1;10892 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01169 P002.0680;04905 P002.0688;05263 P002.0654;05369 P002.0669;05906 P002.0655;08228 P002.0689;08393 P002.0658;08713 P002.0671;08971 P002.0659;08298 P002.0672;08840 P002.0662;08440 P002.0673;09050 P002.0663;10374 P002.0674;10657 P002.0666;10707 P002.0675;10892 P002.0667"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨59, (0, 2), (0, 2), #[0, 0, 0, 0, 1]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01163 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-17905) 8388608, degreeTerms% "01163 1;01166 -1;05109 -1;06107 -1;09576 -1;09735 -1;05582 -1;06509 -1;09667 -1;10248 -1;08228 -1;08713 -1;10374 -1;10707 -1;08393 -1;08971 -1;10657 -1;10892 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01166 P002.0680;05109 P002.0676;05582 P002.0656;06107 P002.0677;06509 P002.0657;08228 P002.0689;08393 P002.0658;08713 P002.0671;08971 P002.0659;09576 P002.0678;09667 P002.0686;09735 P002.0679;10248 P002.0687;10374 P002.0674;10657 P002.0666;10707 P002.0675;10892 P002.0667"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00059.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05206 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-299295) 67108864, degreeTerms% "05206 1;05212 -1;16303 -1;16968 -1;17052 -1;18556 -1;18152 -1;18884 -1;21985 -1;22610 -1;18246 -1;22216 -1;19092 -1;22799 -1;25686 -1;25919 -1;26057 -1;26838 -1;24172 -1;24235 -1;24750 -1;26457 -1;26541 -1;26651 -1;28134 -1;28255 -1;27440 -1;28310 -1;27753 -1;28432 -1;28532 -1;28653 -1;28774 -1;28918 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05212 R002.0854;16303 R002.0855;16968 R002.0856;17052 R002.0857;18556 R002.0858;18152 R002.0859;18884 R002.0860;21985 R002.0861;22610 R002.0862;18246 R002.0863;22216 R002.0864;19092 R002.0865;22799 R002.0866;25686 R002.0867;25919 R002.0868;26057 R002.0869;26838 R002.0870;24172 R002.0871;24235 R002.0872;24750 R002.0873;26457 R002.0874;26541 R002.0875;26651 R002.0876;28134 R002.0877;28255 R002.0878;27440 R002.0879;28310 R002.0880;27753 R002.0881;28432 R002.0882;28532 R002.0883;28653 R002.0884;28774 R002.0885;28918 R002.0886"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05206 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-145637) 8388608, degreeTerms% "05206 1;05211 -1;16436 -1;16968 -1;18404 -1;18556 -1;18464 -1;18884 -1;22543 -1;22610 -1;22072 -1;22216 -1;22702 -1;22799 -1;25864 -1;25919 -1;26772 -1;26838 -1;22180 -1;24235 -1;25780 -1;26457 -1;26103 -1;26651 -1;28189 -1;28255 -1;28279 -1;28310 -1;28366 -1;28432 -1;28587 -1;28653 -1;28840 -1;28918 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05211 R002.0854;16436 R002.0887;16968 R002.0856;18404 R002.0928;18556 R002.0858;18464 R002.0889;18884 R002.0860;22543 R002.0929;22610 R002.0862;22072 R002.0891;22216 R002.0864;22702 R002.0892;22799 R002.0866;25864 R002.0920;25919 R002.0868;26772 R002.0894;26838 R002.0870;22180 R002.0895;24235 R002.0872;25780 R002.0896;26457 R002.0874;26103 R002.0897;26651 R002.0876;28189 R002.0898;28255 R002.0878;28279 R002.0899;28310 R002.0880;28366 R002.0900;28432 R002.0882;28587 R002.0901;28653 R002.0884;28840 R002.0902;28918 R002.0886"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05206 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (616691) 67108864, degreeTerms% "05206 1;05210 -1;16707 -1;17052 -1;18404 -1;18556 -1;21852 -1;21985 -1;22543 -1;22610 -1;18958 -1;19092 -1;22702 -1;22799 -1;26017 -1;26057 -1;26772 -1;26838 -1;24501 -1;24750 -1;25780 -1;26457 -1;28100 -1;28134 -1;28189 -1;28255 -1;27489 -1;27753 -1;28366 -1;28432 -1;28708 -1;28774 -1;28840 -1;28918 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05210 R002.0854;16707 R002.0903;17052 R002.0857;18404 R002.0928;18556 R002.0858;21852 R002.0904;21985 R002.0861;22543 R002.0929;22610 R002.0862;18958 R002.0905;19092 R002.0865;22702 R002.0892;22799 R002.0866;26017 R002.0906;26057 R002.0869;26772 R002.0894;26838 R002.0870;24501 R002.0907;24750 R002.0873;25780 R002.0896;26457 R002.0874;28100 R002.0908;28134 R002.0877;28189 R002.0898;28255 R002.0878;27489 R002.0909;27753 R002.0881;28366 R002.0900;28432 R002.0882;28708 R002.0910;28774 R002.0885;28840 R002.0902;28918 R002.0886"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05206 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-563665) 67108864, degreeTerms% "05206 1;05209 -1;17929 -1;18152 -1;18464 -1;18884 -1;21852 -1;21985 -1;22543 -1;22610 -1;25637 -1;25686 -1;25864 -1;25919 -1;26017 -1;26057 -1;26772 -1;26838 -1;25978 -1;26541 -1;26103 -1;26651 -1;28100 -1;28134 -1;28189 -1;28255 -1;28477 -1;28532 -1;28587 -1;28653 -1;28708 -1;28774 -1;28840 -1;28918 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05209 R002.0854;17929 R002.0930;18152 R002.0859;18464 R002.0889;18884 R002.0860;21852 R002.0904;21985 R002.0861;22543 R002.0929;22610 R002.0862;25637 R002.0912;25686 R002.0867;25864 R002.0920;25919 R002.0868;26017 R002.0906;26057 R002.0869;26772 R002.0894;26838 R002.0870;25978 R002.0931;26541 R002.0875;26103 R002.0897;26651 R002.0876;28100 R002.0908;28134 R002.0877;28189 R002.0898;28255 R002.0878;28477 R002.0914;28532 R002.0883;28587 R002.0901;28653 R002.0884;28708 R002.0910;28774 R002.0885;28840 R002.0902;28918 R002.0886"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05206 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-238543) 16777216, degreeTerms% "05206 1;05208 -1;18018 -1;18246 -1;22072 -1;22216 -1;18958 -1;19092 -1;22702 -1;22799 -1;25637 -1;25686 -1;25864 -1;25919 -1;26017 -1;26057 -1;26772 -1;26838 -1;27410 -1;27440 -1;28279 -1;28310 -1;27489 -1;27753 -1;28366 -1;28432 -1;28477 -1;28532 -1;28587 -1;28653 -1;28708 -1;28774 -1;28840 -1;28918 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05208 R002.0854;18018 R002.0915;18246 R002.0863;22072 R002.0891;22216 R002.0864;18958 R002.0905;19092 R002.0865;22702 R002.0892;22799 R002.0866;25637 R002.0912;25686 R002.0867;25864 R002.0920;25919 R002.0868;26017 R002.0906;26057 R002.0869;26772 R002.0894;26838 R002.0870;27410 R002.0922;27440 R002.0879;28279 R002.0899;28310 R002.0880;27489 R002.0909;27753 R002.0881;28366 R002.0900;28432 R002.0882;28477 R002.0914;28532 R002.0883;28587 R002.0901;28653 R002.0884;28708 R002.0910;28774 R002.0885;28840 R002.0902;28918 R002.0886"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05216
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows05232

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨694, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05206 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-913667) 67108864, degreeTerms% "05206 1;05207 -1;21799 -1;24172 -1;22180 -1;24235 -1;24501 -1;24750 -1;25780 -1;26457 -1;25978 -1;26541 -1;26103 -1;26651 -1;28100 -1;28134 -1;28189 -1;28255 -1;27410 -1;27440 -1;28279 -1;28310 -1;27489 -1;27753 -1;28366 -1;28432 -1;28477 -1;28532 -1;28587 -1;28653 -1;28708 -1;28774 -1;28840 -1;28918 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05207 R002.0854;21799 R002.0921;24172 R002.0871;22180 R002.0895;24235 R002.0872;24501 R002.0907;24750 R002.0873;25780 R002.0896;26457 R002.0874;25978 R002.0931;26541 R002.0875;26103 R002.0897;26651 R002.0876;28100 R002.0908;28134 R002.0877;28189 R002.0898;28255 R002.0878;27410 R002.0922;27440 R002.0879;28279 R002.0899;28310 R002.0880;27489 R002.0909;27753 R002.0881;28366 R002.0900;28432 R002.0882;28477 R002.0914;28532 R002.0883;28587 R002.0901;28653 R002.0884;28708 R002.0910;28774 R002.0885;28840 R002.0902;28918 R002.0886"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00694.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00598 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-3933949) 67108864, degreeTerms% "00598 1;00607 -1;01538 -1;02804 -1;01788 -1;03353 -1;02941 -1;03534 -1;03476 -1;03715 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00607 P001.0478;01538 P002.0776;01788 P002.0769;02804 P002.0817;03353 P002.0771;02941 P002.0820;03476 P002.0773;03534 P002.0813;03715 P002.0775"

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
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00598 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3565535) 67108864, degreeTerms% "00598 1;00600 -1;02047 -1;02804 -1;03029 -1;03353 -1;03107 -1;03534 -1;03611 -1;03715 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00600 P001.0478;02047 P002.0780;02804 P002.0817;03029 P002.0770;03353 P002.0771;03107 P002.0781;03534 P002.0813;03611 P002.0822;03715 P002.0775"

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

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00598 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-156041) 4194304, degreeTerms% "00598 1;00603 -1;01670 -1;01788 -1;03029 -1;03353 -1;03066 -1;03476 -1;03611 -1;03715 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00603 P001.0478;01670 P002.0768;01788 P002.0769;03029 P002.0770;03353 P002.0771;03066 P002.0772;03476 P002.0773;03611 P002.0822;03715 P002.0775"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 2 ⟨31, (0, 2), (0, 2), #[1, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v00598 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1672185) 33554432, degreeTerms% "00598 1;00599 -1;02251 -1;02941 -1;03107 -1;03534 -1;03066 -1;03476 -1;03611 -1;03715 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "00599 P001.0478;02251 P002.0814;02941 P002.0820;03066 P002.0772;03476 P002.0773;03107 P002.0781;03534 P002.0813;03611 P002.0822;03715 P002.0775"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size4Mask00031.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02038 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (1374109) 67108864, degreeTerms% "02038 1;02042 -1;05219 -1;06408 -1;07502 -1;08913 -1;08661 -1;09182 -1;12023 -1;12141 -1;09861 -1;12649 -1;11001 -1;13419 -1;13462 -1;13665 -1;13969 -1;14245 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02042 P003.0966;05219 P003.0983;06408 P003.0968;07502 P003.0984;08913 P003.0970;08661 P003.0985;09182 P003.0972;12023 P003.0986;12141 P003.0974;09861 P003.0987;12649 P003.0999;11001 P003.0988;13419 P003.1000;13462 P003.0989;13665 P003.0980;13969 P003.0990;14245 P003.0982"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02038 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-102725) 16777216, degreeTerms% "02038 1;02047 -1;04564 -1;06408 -1;06463 -1;08913 -1;06659 -1;09182 -1;09220 -1;12141 -1;12376 -1;12649 -1;12674 -1;13419 -1;12877 -1;13665 -1;13724 -1;14245 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02047 P003.0966;04564 P003.0967;06408 P003.0968;06463 P003.0969;08913 P003.0970;06659 P003.0971;09182 P003.0972;09220 P003.0973;12141 P003.0974;12376 P003.0975;12649 P003.0999;12674 P003.0977;13419 P003.1000;12877 P003.0979;13665 P003.0980;13724 P003.0981;14245 P003.0982"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02038 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-40671) 33554432, degreeTerms% "02038 1;02041 -1;05371 -1;07502 -1;06463 -1;08913 -1;08715 -1;12023 -1;09220 -1;12141 -1;09986 -1;11001 -1;12674 -1;13419 -1;13521 -1;13969 -1;13724 -1;14245 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02041 P003.0966;05371 P003.0991;06463 P003.0969;07502 P003.0984;08913 P003.0970;08715 P003.0992;09220 P003.0973;12023 P003.0986;12141 P003.0974;09986 P003.0993;12674 P003.0977;11001 P003.0988;13419 P003.1000;13521 P003.0994;13724 P003.0981;13969 P003.0990;14245 P003.0982"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02038 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-214905) 33554432, degreeTerms% "02038 1;02040 -1;05825 -1;08661 -1;06659 -1;09182 -1;08715 -1;12023 -1;09220 -1;12141 -1;12749 -1;13462 -1;12877 -1;13665 -1;13521 -1;13969 -1;13724 -1;14245 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02040 P003.0966;05825 P003.0995;06659 P003.0971;08661 P003.0985;09182 P003.0972;08715 P003.0992;09220 P003.0973;12023 P003.0986;12141 P003.0974;12749 P003.0996;12877 P003.0979;13462 P003.0989;13665 P003.0980;13521 P003.0994;13724 P003.0981;13969 P003.0990;14245 P003.0982"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨187, (0, 1), (0, 1), #[0, 1, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v02038 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-585953) 16777216, degreeTerms% "02038 1;02039 -1;08621 -1;09861 -1;12376 -1;12649 -1;09986 -1;11001 -1;12674 -1;13419 -1;12749 -1;13462 -1;12877 -1;13665 -1;13521 -1;13969 -1;13724 -1;14245 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "02039 P003.0966;08621 P003.0997;12376 P003.0975;09861 P003.0987;12649 P003.0999;09986 P003.0993;12674 P003.0977;11001 P003.0988;13419 P003.1000;12749 P003.0996;12877 P003.0979;13462 P003.0989;13665 P003.0980;13521 P003.0994;13724 P003.0981;13969 P003.0990;14245 P003.0982"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00187.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01526 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-272405) 16777216, degreeTerms% "01526 1;01538 -1;04153 -1;05691 -1;04397 -1;06859 -1;05743 -1;08482 -1;06912 -1;09405 -1;07358 -1;10114 -1;07983 -1;10796 -1;10140 -1;11343 -1;10827 -1;11683 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01538 P002.0776;04153 P002.0782;04397 P002.0783;05691 P002.0823;06859 P002.0785;05743 P002.0824;06912 P002.0787;08482 P002.0815;09405 P002.0789;07358 P002.0790;07983 P002.0791;10114 P002.0792;10796 P002.0793;10140 P002.0825;10827 P002.0826;11343 P002.0796;11683 P002.0797"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01526 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-223673) 67108864, degreeTerms% "01526 1;01529 -1;05218 -1;05691 -1;06463 -1;06859 -1;08342 -1;08482 -1;09220 -1;09405 -1;09858 -1;10114 -1;10477 -1;10796 -1;11118 -1;11343 -1;11528 -1;11683 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01529 P002.0776;05218 P002.0807;05691 P002.0823;06463 P002.0799;06859 P002.0785;08342 P002.0808;08482 P002.0815;09220 P002.0801;09405 P002.0789;09858 P002.0809;10114 P002.0792;10477 P002.0803;10796 P002.0793;11118 P002.0810;11343 P002.0796;11528 P002.0805;11683 P002.0797"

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
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01526 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (149939) 16777216, degreeTerms% "01526 1;01533 -1;04276 -1;04397 -1;06463 -1;06859 -1;06510 -1;06912 -1;09220 -1;09405 -1;07680 -1;07983 -1;10477 -1;10796 -1;10580 -1;10827 -1;11528 -1;11683 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01533 P002.0776;04276 P002.0798;04397 P002.0783;06463 P002.0799;06859 P002.0785;06510 P002.0800;06912 P002.0787;09220 P002.0801;09405 P002.0789;07680 P002.0802;07983 P002.0791;10477 P002.0803;10796 P002.0793;10580 P002.0804;10827 P002.0826;11528 P002.0805;11683 P002.0797"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01526 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-554751) 67108864, degreeTerms% "01526 1;01528 -1;05307 -1;05743 -1;08342 -1;08482 -1;06510 -1;06912 -1;09220 -1;09405 -1;09947 -1;10140 -1;11118 -1;11343 -1;10580 -1;10827 -1;11528 -1;11683 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01528 P002.0776;05307 P002.0816;05743 P002.0824;06510 P002.0800;06912 P002.0787;08342 P002.0808;08482 P002.0815;09220 P002.0801;09405 P002.0789;09947 P002.0812;10140 P002.0825;10580 P002.0804;10827 P002.0826;11118 P002.0810;11343 P002.0796;11528 P002.0805;11683 P002.0797"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨63, (0, 2), (0, 2), #[0, 0, 1, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v01526 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (664409) 67108864, degreeTerms% "01526 1;01527 -1;07157 -1;07358 -1;09858 -1;10114 -1;07680 -1;07983 -1;10477 -1;10796 -1;09947 -1;10140 -1;11118 -1;11343 -1;10580 -1;10827 -1;11528 -1;11683 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "01527 P002.0776;07157 P002.0811;07358 P002.0790;07680 P002.0802;07983 P002.0791;09858 P002.0809;10114 P002.0792;10477 P002.0803;10796 P002.0793;09947 P002.0812;10140 P002.0825;10580 P002.0804;10827 P002.0826;11118 P002.0810;11343 P002.0796;11528 P002.0805;11683 P002.0797"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00063.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨695, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v05213 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-162221) 33554432, degreeTerms% "05213 1;05219 -1;16304 -1;16969 -1;17087 -1;18557 -1;18155 -1;18886 -1;21989 -1;22612 -1;18307 -1;22281 -1;19232 -1;22851 -1;25695 -1;25920 -1;26237 -1;26917 -1;24175 -1;24237 -1;24811 -1;26459 -1;26542 -1;26652 -1;28201 -1;28965 -1;27574 -1;28388 -1;27889 -1;29057 -1;29175 -1;29319 -1;29463 -1;29632 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "05219 R002.0936;16304 R002.0937;16969 R002.0938;17087 R002.0939;18557 R002.0940;18155 R002.0941;18886 R002.0942;21989 R002.0943;22612 R002.0944;18307 R002.0945;22281 R002.0946;19232 R002.0947;22851 R002.0948;25695 R002.0949;25920 R002.0950;26237 R002.0951;26917 R002.0952;24175 R002.0953;24237 R002.0954;24811 R002.0955;26459 R002.0956;26542 R002.0957;26652 R002.0958;28201 R002.0959;28965 R003.0960;27574 R003.0961;28388 R003.0962;27889 R003.0963;29057 R003.0964;29175 R003.0965;29319 R003.0966;29463 R003.0967;29632 R003.0968"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00695.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows05232
end
