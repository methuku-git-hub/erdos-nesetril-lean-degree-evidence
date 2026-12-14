module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part009
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08448
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00758
public import ENReplay.Keys.P014
public import ENReplay.Keys.P030
public import ENReplay.Keys.P031
public import ENReplay.Keys.P033
public import ENReplay.Keys.P034
public import ENReplay.Keys.P035
public import ENReplay.Keys.P038
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P046
public import ENReplay.Keys.P048
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows08576

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07215 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3348169) 67108864, degreeTerms% "07215 1;07216 -1;22104 -1;24570 -1;25155 -1;25238 -1;27465 -1;27635 -1;28533 -1;28775 -1;27489 -1;27669 -1;28552 -1;28805 -1;32331 -1;32427 -1;32852 -1;32968 -1;23623 -1;32545 -1;34778 -1;34806 -1;33109 -1;35011 -1;35250 -1;35301 -1;33118 -1;35018 -1;35258 -1;35309 -1;35455 -1;35479 -1;35521 -1;35566 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07216 B08448.201;22104 B08448.202;24570 B08448.149;25155 B08448.177;25238 B08448.150;27465 B08448.191;27635 B08448.151;28533 B08448.178;28775 B08448.152;27489 B08448.198;27669 B08448.153;28552 B08448.179;28805 B08448.154;32331 B08448.192;32427 B08448.155;32852 B08448.180;32968 B08448.156;23623 B08448.203;32545 B08448.165;34778 B08448.185;34806 B08448.166;33109 B08448.195;35011 B08448.167;35250 B08448.186;35301 B08448.168;33118 B08448.200;35018 B08448.169;35258 B08448.187;35309 B08448.170;35455 B08448.196;35479 B08448.171;35521 B08448.188;35566 B08448.172"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def row1 : WeightedRow := ⟨mkRat (-3348169) 67108864, degreeTerms% "07215 1;07216 -1;22104 -1;24570 -1;25155 -1;25238 -1;27465 -1;27635 -1;28533 -1;28775 -1;27489 -1;27669 -1;28552 -1;28805 -1;32331 -1;32427 -1;32852 -1;32968 -1;23623 -1;32545 -1;34778 -1;34806 -1;33109 -1;35011 -1;35250 -1;35301 -1;33118 -1;35018 -1;35258 -1;35309 -1;35455 -1;35479 -1;35521 -1;35566 -1"⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07221 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2930363) 67108864, degreeTerms% "07221 1;07225 -1;16816 -1;17484 -1;19906 -2;20277 -2;23575 -1;23845 -1;24571 -2;25240 -2;27639 -4;28778 -4;32428 -2;32969 -2;32546 -1;34807 -1;35012 -2;35302 -2;35480 -1;35567 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07225 B08448.140;16816 B08448.141;17484 B08448.142;19906 B08448.143;20277 B08448.144;19906 B08448.145;20277 B08448.146;23575 B08448.147;23845 B08448.148;24571 B08448.149;25240 B08448.150;27639 B08448.151;28778 B08448.152;27639 B08448.153;28778 B08448.154;32428 B08448.155;32969 B08448.156;24571 B08448.157;25240 B08448.158;27639 B08448.159;28778 B08448.160;27639 B08448.161;28778 B08448.162;32428 B08448.163;32969 B08448.164;32546 B08448.165;34807 B08448.166;35012 B08448.167;35302 B08448.168;35012 B08448.169;35302 B08448.170;35480 B08448.171;35567 B08448.172"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07221 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-9941895) 67108864, degreeTerms% "07221 1;07224 -1;17289 -1;17484 -1;20136 -2;20277 -2;23777 -1;23845 -1;25157 -2;25240 -2;28535 -4;28778 -4;32853 -2;32969 -2;34779 -1;34807 -1;35251 -2;35302 -2;35522 -1;35567 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07224 B08448.140;17289 B08448.173;17484 B08448.142;20136 B08448.174;20277 B08448.144;20136 B08448.175;20277 B08448.146;23777 B08448.176;23845 B08448.148;25157 B08448.177;25240 B08448.150;28535 B08448.178;28778 B08448.152;28535 B08448.179;28778 B08448.154;32853 B08448.180;32969 B08448.156;25157 B08448.181;25240 B08448.158;28535 B08448.182;28778 B08448.160;28535 B08448.183;28778 B08448.162;32853 B08448.184;32969 B08448.164;34779 B08448.185;34807 B08448.166;35251 B08448.186;35302 B08448.168;35251 B08448.187;35302 B08448.170;35522 B08448.188;35567 B08448.172"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07221 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-537) 16777216, degreeTerms% "07221 1;07223 -1;18942 -1;19906 -1;20136 -1;20277 -1;23527 -1;23575 -1;23777 -1;23845 -1;27468 -2;27639 -2;28535 -2;28778 -2;32332 -2;32428 -2;32853 -2;32969 -2;33112 -1;35012 -1;35251 -1;35302 -1;35456 -1;35480 -1;35522 -1;35567 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07223 B08448.204;18942 B08448.189;19906 B08448.143;20136 B08448.174;20277 B08448.144;23527 B08448.190;23575 B08448.147;23777 B08448.176;23845 B08448.148;27468 B08448.191;27639 B08448.151;28535 B08448.178;28778 B08448.152;32332 B08448.192;32428 B08448.155;32853 B08448.180;32969 B08448.156;27468 B08448.193;27639 B08448.159;28535 B08448.182;28778 B08448.160;32332 B08448.194;32428 B08448.163;32853 B08448.184;32969 B08448.164;33112 B08448.195;35012 B08448.167;35251 B08448.186;35302 B08448.168;35456 B08448.196;35480 B08448.171;35522 B08448.188;35567 B08448.172"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-537) 16777216, degreeTerms% "07221 1;07223 -1;18942 -1;19906 -1;20136 -1;20277 -1;23527 -1;23575 -1;23777 -1;23845 -1;27468 -2;27639 -2;28535 -2;28778 -2;32332 -2;32428 -2;32853 -2;32969 -2;33112 -1;35012 -1;35251 -1;35302 -1;35456 -1;35480 -1;35522 -1;35567 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07221 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2311307) 33554432, degreeTerms% "07221 1;07222 -1;22105 -1;24571 -1;25157 -1;25240 -1;27468 -2;27639 -2;28535 -2;28778 -2;32332 -1;32428 -1;32853 -1;32969 -1;23624 -1;32546 -1;34779 -1;34807 -1;33112 -2;35012 -2;35251 -2;35302 -2;35456 -1;35480 -1;35522 -1;35567 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07222 B08448.201;22105 B08448.202;24571 B08448.149;25157 B08448.177;25240 B08448.150;27468 B08448.191;27639 B08448.151;28535 B08448.178;28778 B08448.152;27468 B08448.198;27639 B08448.153;28535 B08448.179;28778 B08448.154;32332 B08448.192;32428 B08448.155;32853 B08448.180;32969 B08448.156;23624 B08448.203;32546 B08448.165;34779 B08448.185;34807 B08448.166;33112 B08448.195;35012 B08448.167;35251 B08448.186;35302 B08448.168;33112 B08448.200;35012 B08448.169;35251 B08448.187;35302 B08448.170;35456 B08448.196;35480 B08448.171;35522 B08448.188;35567 B08448.172"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def row7 : WeightedRow := ⟨mkRat (-2311307) 33554432, degreeTerms% "07221 1;07222 -1;22105 -1;24571 -1;25157 -1;25240 -1;27468 -2;27639 -2;28535 -2;28778 -2;32332 -1;32428 -1;32853 -1;32969 -1;23624 -1;32546 -1;34779 -1;34807 -1;33112 -2;35012 -2;35251 -2;35302 -2;35456 -1;35480 -1;35522 -1;35567 -1"⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07226 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-999167) 33554432, degreeTerms% "07226 1;07232 -1;16817 -1;17485 -1;19905 -1;20278 -1;19911 -1;20291 -1;23576 -1;23846 -1;24563 -1;25239 -1;27636 -1;28777 -1;27648 -1;28797 -1;32429 -1;32970 -1;24572 -1;25241 -1;27638 -1;28779 -1;27663 -1;28806 -1;32430 -1;32971 -1;32530 -1;34808 -1;35013 -1;35303 -1;35019 -1;35310 -1;35481 -1;35568 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07232 B08448.140;16817 B08448.141;17485 B08448.142;19905 B08448.143;20278 B08448.144;19911 B08448.145;20291 B08448.146;23576 B08448.147;23846 B08448.148;24563 B08448.149;25239 B08448.150;27636 B08448.151;28777 B08448.152;27648 B08448.153;28797 B08448.154;32429 B08448.155;32970 B08448.156;24572 B08448.157;25241 B08448.158;27638 B08448.159;28779 B08448.160;27663 B08448.161;28806 B08448.162;32430 B08448.163;32971 B08448.164;32530 B08448.165;34808 B08448.166;35013 B08448.167;35303 B08448.168;35019 B08448.169;35310 B08448.170;35481 B08448.171;35568 B08448.172"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07226 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-1912689) 33554432, degreeTerms% "07226 1;07231 -1;17290 -1;17485 -1;20137 -1;20278 -1;20143 -1;20291 -1;23778 -1;23846 -1;25156 -1;25239 -1;28534 -1;28777 -1;28544 -1;28797 -1;32854 -1;32970 -1;25158 -1;25241 -1;28536 -1;28779 -1;28553 -1;28806 -1;32855 -1;32971 -1;34780 -1;34808 -1;35252 -1;35303 -1;35259 -1;35310 -1;35523 -1;35568 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07231 B08448.140;17290 B08448.173;17485 B08448.142;20137 B08448.174;20278 B08448.144;20143 B08448.175;20291 B08448.146;23778 B08448.176;23846 B08448.148;25156 B08448.177;25239 B08448.150;28534 B08448.178;28777 B08448.152;28544 B08448.179;28797 B08448.154;32854 B08448.180;32970 B08448.156;25158 B08448.181;25241 B08448.158;28536 B08448.182;28779 B08448.160;28553 B08448.183;28806 B08448.162;32855 B08448.184;32971 B08448.164;34780 B08448.185;34808 B08448.166;35252 B08448.186;35303 B08448.168;35259 B08448.187;35310 B08448.170;35523 B08448.188;35568 B08448.172"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07226 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-3352135) 67108864, degreeTerms% "07226 1;07230 -1;18941 -1;19905 -1;20137 -1;20278 -1;23528 -1;23576 -1;23778 -1;23846 -1;27466 -1;27636 -1;28534 -1;28777 -1;32333 -1;32429 -1;32854 -1;32970 -1;27467 -1;27638 -1;28536 -1;28779 -1;32334 -1;32430 -1;32855 -1;32971 -1;33091 -1;35013 -1;35252 -1;35303 -1;35457 -1;35481 -1;35523 -1;35568 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07230 B08448.140;18941 B08448.189;19905 B08448.143;20137 B08448.174;20278 B08448.144;23528 B08448.190;23576 B08448.147;23778 B08448.176;23846 B08448.148;27466 B08448.191;27636 B08448.151;28534 B08448.178;28777 B08448.152;32333 B08448.192;32429 B08448.155;32854 B08448.180;32970 B08448.156;27467 B08448.193;27638 B08448.159;28536 B08448.182;28779 B08448.160;32334 B08448.194;32430 B08448.163;32855 B08448.184;32971 B08448.164;33091 B08448.195;35013 B08448.167;35252 B08448.186;35303 B08448.168;35457 B08448.196;35481 B08448.171;35523 B08448.188;35568 B08448.172"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07226 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1371141) 67108864, degreeTerms% "07226 1;07229 -1;18955 -1;19911 -1;20143 -1;20291 -1;23528 -1;23576 -1;23778 -1;23846 -1;27476 -1;27648 -1;28544 -1;28797 -1;32333 -1;32429 -1;32854 -1;32970 -1;27483 -1;27663 -1;28553 -1;28806 -1;32334 -1;32430 -1;32855 -1;32971 -1;33094 -1;35019 -1;35259 -1;35310 -1;35457 -1;35481 -1;35523 -1;35568 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07229 B08448.140;18955 B08448.197;19911 B08448.145;20143 B08448.175;20291 B08448.146;23528 B08448.190;23576 B08448.147;23778 B08448.176;23846 B08448.148;27476 B08448.198;27648 B08448.153;28544 B08448.179;28797 B08448.154;32333 B08448.192;32429 B08448.155;32854 B08448.180;32970 B08448.156;27483 B08448.199;27663 B08448.161;28553 B08448.183;28806 B08448.162;32334 B08448.194;32430 B08448.163;32855 B08448.184;32971 B08448.164;33094 B08448.200;35019 B08448.169;35259 B08448.187;35310 B08448.170;35457 B08448.196;35481 B08448.171;35523 B08448.188;35568 B08448.172"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07226 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-4175349) 67108864, degreeTerms% "07226 1;07228 -1;22084 -1;24563 -1;25156 -1;25239 -1;27466 -1;27636 -1;28534 -1;28777 -1;27476 -1;27648 -1;28544 -1;28797 -1;32333 -1;32429 -1;32854 -1;32970 -1;23615 -1;32530 -1;34780 -1;34808 -1;33091 -1;35013 -1;35252 -1;35303 -1;33094 -1;35019 -1;35259 -1;35310 -1;35457 -1;35481 -1;35523 -1;35568 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07228 B08448.140;22084 B08448.202;24563 B08448.149;25156 B08448.177;25239 B08448.150;27466 B08448.191;27636 B08448.151;28534 B08448.178;28777 B08448.152;27476 B08448.198;27648 B08448.153;28544 B08448.179;28797 B08448.154;32333 B08448.192;32429 B08448.155;32854 B08448.180;32970 B08448.156;23615 B08448.203;32530 B08448.165;34780 B08448.185;34808 B08448.166;33091 B08448.195;35013 B08448.167;35252 B08448.186;35303 B08448.168;33094 B08448.200;35019 B08448.169;35259 B08448.187;35310 B08448.170;35457 B08448.196;35481 B08448.171;35523 B08448.188;35568 B08448.172"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07226 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3697759) 67108864, degreeTerms% "07226 1;07227 -1;22099 -1;24572 -1;25158 -1;25241 -1;27467 -1;27638 -1;28536 -1;28779 -1;27483 -1;27663 -1;28553 -1;28806 -1;32334 -1;32430 -1;32855 -1;32971 -1;23615 -1;32530 -1;34780 -1;34808 -1;33091 -1;35013 -1;35252 -1;35303 -1;33094 -1;35019 -1;35259 -1;35310 -1;35457 -1;35481 -1;35523 -1;35568 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07227 B08448.140;22099 B08448.205;24572 B08448.157;25158 B08448.181;25241 B08448.158;27467 B08448.193;27638 B08448.159;28536 B08448.182;28779 B08448.160;27483 B08448.199;27663 B08448.161;28553 B08448.183;28806 B08448.162;32334 B08448.194;32430 B08448.163;32855 B08448.184;32971 B08448.164;23615 B08448.203;32530 B08448.165;34780 B08448.185;34808 B08448.166;33091 B08448.195;35013 B08448.167;35252 B08448.186;35303 B08448.168;33094 B08448.200;35019 B08448.169;35259 B08448.187;35310 B08448.170;35457 B08448.196;35481 B08448.171;35523 B08448.188;35568 B08448.172"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07233 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-3040771) 33554432, degreeTerms% "07233 1;07239 -1;16819 -1;17486 -1;19908 -1;20280 -1;19919 -1;20293 -1;23577 -1;23848 -1;24574 -1;25242 -1;27642 -1;28781 -1;27672 -1;28808 -1;32431 -1;32973 -1;24576 -1;25243 -1;27643 -1;28782 -1;27673 -1;28809 -1;32432 -1;32974 -1;32542 -1;34811 -1;35016 -1;35307 -1;35022 -1;35314 -1;35485 -1;35569 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07239 B08448.140;16819 B08448.141;17486 B08448.142;19908 B08448.143;20280 B08448.144;19919 B08448.145;20293 B08448.146;23577 B08448.147;23848 B08448.148;24574 B08448.149;25242 B08448.150;27642 B08448.151;28781 B08448.152;27672 B08448.153;28808 B08448.154;32431 B08448.155;32973 B08448.156;24576 B08448.157;25243 B08448.158;27643 B08448.159;28782 B08448.160;27673 B08448.161;28809 B08448.162;32432 B08448.163;32974 B08448.164;32542 B08448.165;34811 B08448.166;35016 B08448.167;35307 B08448.168;35022 B08448.169;35314 B08448.170;35485 B08448.171;35569 B08448.172"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07233 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1929835) 67108864, degreeTerms% "07233 1;07238 -1;17280 -1;17486 -1;20139 -1;20280 -1;20145 -1;20293 -1;23780 -1;23848 -1;25159 -1;25242 -1;28538 -1;28781 -1;28555 -1;28808 -1;32857 -1;32973 -1;25161 -1;25243 -1;28539 -1;28782 -1;28556 -1;28809 -1;32858 -1;32974 -1;34782 -1;34811 -1;35256 -1;35307 -1;35263 -1;35314 -1;35524 -1;35569 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07238 B08448.140;17280 B08448.173;17486 B08448.142;20139 B08448.174;20280 B08448.144;20145 B08448.175;20293 B08448.146;23780 B08448.176;23848 B08448.148;25159 B08448.177;25242 B08448.150;28538 B08448.178;28781 B08448.152;28555 B08448.179;28808 B08448.154;32857 B08448.180;32973 B08448.156;25161 B08448.181;25243 B08448.158;28539 B08448.182;28782 B08448.160;28556 B08448.183;28809 B08448.162;32858 B08448.184;32974 B08448.164;34782 B08448.185;34811 B08448.166;35256 B08448.186;35307 B08448.168;35263 B08448.187;35314 B08448.170;35524 B08448.188;35569 B08448.172"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08576
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08592

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07233 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (3466689) 67108864, degreeTerms% "07233 1;07237 -1;18943 -1;19908 -1;20139 -1;20280 -1;23529 -1;23577 -1;23780 -1;23848 -1;27471 -1;27642 -1;28538 -1;28781 -1;32335 -1;32431 -1;32857 -1;32973 -1;27472 -1;27643 -1;28539 -1;28782 -1;32336 -1;32432 -1;32858 -1;32974 -1;33105 -1;35016 -1;35256 -1;35307 -1;35461 -1;35485 -1;35524 -1;35569 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07237 B08448.140;18943 B08448.189;19908 B08448.143;20139 B08448.174;20280 B08448.144;23529 B08448.190;23577 B08448.147;23780 B08448.176;23848 B08448.148;27471 B08448.191;27642 B08448.151;28538 B08448.178;28781 B08448.152;32335 B08448.192;32431 B08448.155;32857 B08448.180;32973 B08448.156;27472 B08448.193;27643 B08448.159;28539 B08448.182;28782 B08448.160;32336 B08448.194;32432 B08448.163;32858 B08448.184;32974 B08448.164;33105 B08448.195;35016 B08448.167;35256 B08448.186;35307 B08448.168;35461 B08448.196;35485 B08448.171;35524 B08448.188;35569 B08448.172"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07233 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (693515) 67108864, degreeTerms% "07233 1;07236 -1;18959 -1;19919 -1;20145 -1;20293 -1;23529 -1;23577 -1;23780 -1;23848 -1;27492 -1;27672 -1;28555 -1;28808 -1;32335 -1;32431 -1;32857 -1;32973 -1;27493 -1;27673 -1;28556 -1;28809 -1;32336 -1;32432 -1;32858 -1;32974 -1;33108 -1;35022 -1;35263 -1;35314 -1;35461 -1;35485 -1;35524 -1;35569 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07236 B08448.140;18959 B08448.197;19919 B08448.145;20145 B08448.175;20293 B08448.146;23529 B08448.190;23577 B08448.147;23780 B08448.176;23848 B08448.148;27492 B08448.198;27672 B08448.153;28555 B08448.179;28808 B08448.154;32335 B08448.192;32431 B08448.155;32857 B08448.180;32973 B08448.156;27493 B08448.199;27673 B08448.161;28556 B08448.183;28809 B08448.162;32336 B08448.194;32432 B08448.163;32858 B08448.184;32974 B08448.164;33108 B08448.200;35022 B08448.169;35263 B08448.187;35314 B08448.170;35461 B08448.196;35485 B08448.171;35524 B08448.188;35569 B08448.172"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07233 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-5953837) 33554432, degreeTerms% "07233 1;07235 -1;22090 -1;24574 -1;25159 -1;25242 -1;27471 -1;27642 -1;28538 -1;28781 -1;27492 -1;27672 -1;28555 -1;28808 -1;32335 -1;32431 -1;32857 -1;32973 -1;23621 -1;32542 -1;34782 -1;34811 -1;33105 -1;35016 -1;35256 -1;35307 -1;33108 -1;35022 -1;35263 -1;35314 -1;35461 -1;35485 -1;35524 -1;35569 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07235 B08448.140;22090 B08448.202;24574 B08448.149;25159 B08448.177;25242 B08448.150;27471 B08448.191;27642 B08448.151;28538 B08448.178;28781 B08448.152;27492 B08448.198;27672 B08448.153;28555 B08448.179;28808 B08448.154;32335 B08448.192;32431 B08448.155;32857 B08448.180;32973 B08448.156;23621 B08448.203;32542 B08448.165;34782 B08448.185;34811 B08448.166;33105 B08448.195;35016 B08448.167;35256 B08448.186;35307 B08448.168;33108 B08448.200;35022 B08448.169;35263 B08448.187;35314 B08448.170;35461 B08448.196;35485 B08448.171;35524 B08448.188;35569 B08448.172"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07233 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-1376945) 8388608, degreeTerms% "07233 1;07234 -1;22102 -1;24576 -1;25161 -1;25243 -1;27472 -1;27643 -1;28539 -1;28782 -1;27493 -1;27673 -1;28556 -1;28809 -1;32336 -1;32432 -1;32858 -1;32974 -1;23621 -1;32542 -1;34782 -1;34811 -1;33105 -1;35016 -1;35256 -1;35307 -1;33108 -1;35022 -1;35263 -1;35314 -1;35461 -1;35485 -1;35524 -1;35569 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07234 B08448.140;22102 B08448.205;24576 B08448.157;25161 B08448.181;25243 B08448.158;27472 B08448.193;27643 B08448.159;28539 B08448.182;28782 B08448.160;27493 B08448.199;27673 B08448.161;28556 B08448.183;28809 B08448.162;32336 B08448.194;32432 B08448.163;32858 B08448.184;32974 B08448.164;23621 B08448.203;32542 B08448.165;34782 B08448.185;34811 B08448.166;33105 B08448.195;35016 B08448.167;35256 B08448.186;35307 B08448.168;33108 B08448.200;35022 B08448.169;35263 B08448.187;35314 B08448.170;35461 B08448.196;35485 B08448.171;35524 B08448.188;35569 B08448.172"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07240 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (27821) 33554432, degreeTerms% "07240 1;07245 -1;16820 -1;17487 -1;19907 -1;20282 -1;19917 -1;20295 -1;23578 -1;23851 -1;24577 -2;25244 -2;27641 -2;28784 -2;27671 -2;28811 -2;32436 -2;32978 -2;32548 -1;34812 -1;35017 -1;35308 -1;35023 -1;35315 -1;35486 -1;35570 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07245 B08448.140;16820 B08448.141;17487 B08448.142;19907 B08448.143;20282 B08448.144;19917 B08448.145;20295 B08448.146;23578 B08448.147;23851 B08448.148;24577 B08448.149;25244 B08448.150;27641 B08448.151;28784 B08448.152;27671 B08448.153;28811 B08448.154;32436 B08448.155;32978 B08448.156;24577 B08448.157;25244 B08448.158;27641 B08448.159;28784 B08448.160;27671 B08448.161;28811 B08448.162;32436 B08448.163;32978 B08448.164;32548 B08448.165;34812 B08448.166;35017 B08448.167;35308 B08448.168;35023 B08448.169;35315 B08448.170;35486 B08448.171;35570 B08448.172"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07240 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-20261) 2097152, degreeTerms% "07240 1;07244 -1;17291 -1;17487 -1;20141 -1;20282 -1;20147 -1;20295 -1;23783 -1;23851 -1;25162 -2;25244 -2;28541 -2;28784 -2;28558 -2;28811 -2;32862 -2;32978 -2;34783 -1;34812 -1;35257 -1;35308 -1;35264 -1;35315 -1;35525 -1;35570 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07244 B08448.140;17291 B08448.173;17487 B08448.142;20141 B08448.174;20282 B08448.144;20147 B08448.175;20295 B08448.146;23783 B08448.176;23851 B08448.148;25162 B08448.177;25244 B08448.150;28541 B08448.178;28784 B08448.152;28558 B08448.179;28811 B08448.154;32862 B08448.180;32978 B08448.156;25162 B08448.181;25244 B08448.158;28541 B08448.182;28784 B08448.160;28558 B08448.183;28811 B08448.162;32862 B08448.184;32978 B08448.164;34783 B08448.185;34812 B08448.166;35257 B08448.186;35308 B08448.168;35264 B08448.187;35315 B08448.170;35525 B08448.188;35570 B08448.172"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07240 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (375767) 16777216, degreeTerms% "07240 1;07243 -1;18939 -1;19907 -1;20141 -1;20282 -1;23530 -1;23578 -1;23783 -1;23851 -1;27470 -2;27641 -2;28541 -2;28784 -2;32340 -2;32436 -2;32862 -2;32978 -2;33110 -1;35017 -1;35257 -1;35308 -1;35462 -1;35486 -1;35525 -1;35570 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07243 B08448.140;18939 B08448.189;19907 B08448.143;20141 B08448.174;20282 B08448.144;23530 B08448.190;23578 B08448.147;23783 B08448.176;23851 B08448.148;27470 B08448.191;27641 B08448.151;28541 B08448.178;28784 B08448.152;32340 B08448.192;32436 B08448.155;32862 B08448.180;32978 B08448.156;27470 B08448.193;27641 B08448.159;28541 B08448.182;28784 B08448.160;32340 B08448.194;32436 B08448.163;32862 B08448.184;32978 B08448.164;33110 B08448.195;35017 B08448.167;35257 B08448.186;35308 B08448.168;35462 B08448.196;35486 B08448.171;35525 B08448.188;35570 B08448.172"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07240 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1475873) 67108864, degreeTerms% "07240 1;07242 -1;18947 -1;19917 -1;20147 -1;20295 -1;23530 -1;23578 -1;23783 -1;23851 -1;27491 -2;27671 -2;28558 -2;28811 -2;32340 -2;32436 -2;32862 -2;32978 -2;33115 -1;35023 -1;35264 -1;35315 -1;35462 -1;35486 -1;35525 -1;35570 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07242 B08448.140;18947 B08448.197;19917 B08448.145;20147 B08448.175;20295 B08448.146;23530 B08448.190;23578 B08448.147;23783 B08448.176;23851 B08448.148;27491 B08448.198;27671 B08448.153;28558 B08448.179;28811 B08448.154;32340 B08448.192;32436 B08448.155;32862 B08448.180;32978 B08448.156;27491 B08448.199;27671 B08448.161;28558 B08448.183;28811 B08448.162;32340 B08448.194;32436 B08448.163;32862 B08448.184;32978 B08448.164;33115 B08448.200;35023 B08448.169;35264 B08448.187;35315 B08448.170;35462 B08448.196;35486 B08448.171;35525 B08448.188;35570 B08448.172"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07240 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-627955) 67108864, degreeTerms% "07240 1;07241 -1;22106 -1;24577 -1;25162 -1;25244 -1;27470 -1;27641 -1;28541 -1;28784 -1;27491 -1;27671 -1;28558 -1;28811 -1;32340 -1;32436 -1;32862 -1;32978 -1;23625 -1;32548 -1;34783 -1;34812 -1;33110 -1;35017 -1;35257 -1;35308 -1;33115 -1;35023 -1;35264 -1;35315 -1;35462 -1;35486 -1;35525 -1;35570 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07241 B08448.201;22106 B08448.202;24577 B08448.149;25162 B08448.177;25244 B08448.150;27470 B08448.191;27641 B08448.151;28541 B08448.178;28784 B08448.152;27491 B08448.198;27671 B08448.153;28558 B08448.179;28811 B08448.154;32340 B08448.192;32436 B08448.155;32862 B08448.180;32978 B08448.156;23625 B08448.203;32548 B08448.165;34783 B08448.185;34812 B08448.166;33110 B08448.195;35017 B08448.167;35257 B08448.186;35308 B08448.168;33115 B08448.200;35023 B08448.169;35264 B08448.187;35315 B08448.170;35462 B08448.196;35486 B08448.171;35525 B08448.188;35570 B08448.172"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (-627955) 67108864, degreeTerms% "07240 1;07241 -1;22106 -1;24577 -1;25162 -1;25244 -1;27470 -1;27641 -1;28541 -1;28784 -1;27491 -1;27671 -1;28558 -1;28811 -1;32340 -1;32436 -1;32862 -1;32978 -1;23625 -1;32548 -1;34783 -1;34812 -1;33110 -1;35017 -1;35257 -1;35308 -1;33115 -1;35023 -1;35264 -1;35315 -1;35462 -1;35486 -1;35525 -1;35570 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07246 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-1047975) 33554432, degreeTerms% "07246 1;07251 -1;16821 -1;17488 -1;19909 -2;20296 -2;23580 -1;23852 -1;24562 -1;25246 -1;27645 -2;28796 -2;32437 -1;32979 -1;24578 -1;25254 -1;27662 -2;28813 -2;32444 -1;32987 -1;32524 -1;34813 -1;35024 -2;35316 -2;35487 -1;35571 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07251 B08448.140;16821 B08448.141;17488 B08448.142;19909 B08448.143;20296 B08448.144;19909 B08448.145;20296 B08448.146;23580 B08448.147;23852 B08448.148;24562 B08448.149;25246 B08448.150;27645 B08448.151;28796 B08448.152;27645 B08448.153;28796 B08448.154;32437 B08448.155;32979 B08448.156;24578 B08448.157;25254 B08448.158;27662 B08448.159;28813 B08448.160;27662 B08448.161;28813 B08448.162;32444 B08448.163;32987 B08448.164;32524 B08448.165;34813 B08448.166;35024 B08448.167;35316 B08448.168;35024 B08448.169;35316 B08448.170;35487 B08448.171;35571 B08448.172"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07246 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-3352979) 67108864, degreeTerms% "07246 1;07250 -1;17292 -1;17488 -1;20148 -2;20296 -2;23784 -1;23852 -1;25164 -1;25246 -1;28543 -2;28796 -2;32863 -1;32979 -1;25171 -1;25254 -1;28560 -2;28813 -2;32871 -1;32987 -1;34784 -1;34813 -1;35265 -2;35316 -2;35526 -1;35571 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07250 B08448.140;17292 B08448.173;17488 B08448.142;20148 B08448.174;20296 B08448.144;20148 B08448.175;20296 B08448.146;23784 B08448.176;23852 B08448.148;25164 B08448.177;25246 B08448.150;28543 B08448.178;28796 B08448.152;28543 B08448.179;28796 B08448.154;32863 B08448.180;32979 B08448.156;25171 B08448.181;25254 B08448.158;28560 B08448.182;28813 B08448.160;28560 B08448.183;28813 B08448.162;32871 B08448.184;32987 B08448.164;34784 B08448.185;34813 B08448.166;35265 B08448.186;35316 B08448.168;35265 B08448.187;35316 B08448.170;35526 B08448.188;35571 B08448.172"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07246 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (62993) 16777216, degreeTerms% "07246 1;07249 -1;18953 -1;19909 -1;20148 -1;20296 -1;23533 -1;23580 -1;23784 -1;23852 -1;27474 -1;27645 -1;28543 -1;28796 -1;32341 -1;32437 -1;32863 -1;32979 -1;27482 -1;27662 -1;28560 -1;28813 -1;32348 -1;32444 -1;32871 -1;32987 -1;33085 -1;35024 -1;35265 -1;35316 -1;35463 -1;35487 -1;35526 -1;35571 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07249 B08448.204;18953 B08448.189;19909 B08448.143;20148 B08448.174;20296 B08448.144;23533 B08448.190;23580 B08448.147;23784 B08448.176;23852 B08448.148;27474 B08448.191;27645 B08448.151;28543 B08448.178;28796 B08448.152;32341 B08448.192;32437 B08448.155;32863 B08448.180;32979 B08448.156;27482 B08448.193;27662 B08448.159;28560 B08448.182;28813 B08448.160;32348 B08448.194;32444 B08448.163;32871 B08448.184;32987 B08448.164;33085 B08448.195;35024 B08448.167;35265 B08448.186;35316 B08448.168;35463 B08448.196;35487 B08448.171;35526 B08448.188;35571 B08448.172"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (62993) 16777216, degreeTerms% "07246 1;07249 -1;18953 -1;19909 -1;20148 -1;20296 -1;23533 -1;23580 -1;23784 -1;23852 -1;27474 -1;27645 -1;28543 -1;28796 -1;32341 -1;32437 -1;32863 -1;32979 -1;27482 -1;27662 -1;28560 -1;28813 -1;32348 -1;32444 -1;32871 -1;32987 -1;33085 -1;35024 -1;35265 -1;35316 -1;35463 -1;35487 -1;35526 -1;35571 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07246 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2251309) 67108864, degreeTerms% "07246 1;07248 -1;22079 -1;24562 -1;25164 -1;25246 -1;27474 -2;27645 -2;28543 -2;28796 -2;32341 -1;32437 -1;32863 -1;32979 -1;23611 -1;32524 -1;34784 -1;34813 -1;33085 -2;35024 -2;35265 -2;35316 -2;35463 -1;35487 -1;35526 -1;35571 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07248 B08448.140;22079 B08448.202;24562 B08448.149;25164 B08448.177;25246 B08448.150;27474 B08448.191;27645 B08448.151;28543 B08448.178;28796 B08448.152;27474 B08448.198;27645 B08448.153;28543 B08448.179;28796 B08448.154;32341 B08448.192;32437 B08448.155;32863 B08448.180;32979 B08448.156;23611 B08448.203;32524 B08448.165;34784 B08448.185;34813 B08448.166;33085 B08448.195;35024 B08448.167;35265 B08448.186;35316 B08448.168;33085 B08448.200;35024 B08448.169;35265 B08448.187;35316 B08448.170;35463 B08448.196;35487 B08448.171;35526 B08448.188;35571 B08448.172"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07246 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3886521) 67108864, degreeTerms% "07246 1;07247 -1;22097 -1;24578 -1;25171 -1;25254 -1;27482 -2;27662 -2;28560 -2;28813 -2;32348 -1;32444 -1;32871 -1;32987 -1;23611 -1;32524 -1;34784 -1;34813 -1;33085 -2;35024 -2;35265 -2;35316 -2;35463 -1;35487 -1;35526 -1;35571 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07247 B08448.140;22097 B08448.205;24578 B08448.157;25171 B08448.181;25254 B08448.158;27482 B08448.193;27662 B08448.159;28560 B08448.182;28813 B08448.160;27482 B08448.199;27662 B08448.161;28560 B08448.183;28813 B08448.162;32348 B08448.194;32444 B08448.163;32871 B08448.184;32987 B08448.164;23611 B08448.203;32524 B08448.165;34784 B08448.185;34813 B08448.166;33085 B08448.195;35024 B08448.167;35265 B08448.186;35316 B08448.168;33085 B08448.200;35024 B08448.169;35265 B08448.187;35316 B08448.170;35463 B08448.196;35487 B08448.171;35526 B08448.188;35571 B08448.172"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex5 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08592
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08608

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07252 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-777685) 16777216, degreeTerms% "07252 1;07256 -1;16822 -1;17489 -1;19910 -2;20297 -2;23581 -1;23853 -1;24564 -2;25248 -2;27647 -4;28798 -4;32438 -2;32980 -2;32527 -1;34814 -1;35025 -2;35317 -2;35488 -1;35572 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07256 B08448.140;16822 B08448.141;17489 B08448.142;19910 B08448.143;20297 B08448.144;19910 B08448.145;20297 B08448.146;23581 B08448.147;23853 B08448.148;24564 B08448.149;25248 B08448.150;27647 B08448.151;28798 B08448.152;27647 B08448.153;28798 B08448.154;32438 B08448.155;32980 B08448.156;24564 B08448.157;25248 B08448.158;27647 B08448.159;28798 B08448.160;27647 B08448.161;28798 B08448.162;32438 B08448.163;32980 B08448.164;32527 B08448.165;34814 B08448.166;35025 B08448.167;35317 B08448.168;35025 B08448.169;35317 B08448.170;35488 B08448.171;35572 B08448.172"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07252 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-884127) 33554432, degreeTerms% "07252 1;07255 -1;17293 -1;17489 -1;20149 -2;20297 -2;23785 -1;23853 -1;25165 -2;25248 -2;28545 -4;28798 -4;32864 -2;32980 -2;34785 -1;34814 -1;35266 -2;35317 -2;35527 -1;35572 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07255 B08448.140;17293 B08448.173;17489 B08448.142;20149 B08448.174;20297 B08448.144;20149 B08448.175;20297 B08448.146;23785 B08448.176;23853 B08448.148;25165 B08448.177;25248 B08448.150;28545 B08448.178;28798 B08448.152;28545 B08448.179;28798 B08448.154;32864 B08448.180;32980 B08448.156;25165 B08448.181;25248 B08448.158;28545 B08448.182;28798 B08448.160;28545 B08448.183;28798 B08448.162;32864 B08448.184;32980 B08448.164;34785 B08448.185;34814 B08448.166;35266 B08448.186;35317 B08448.168;35266 B08448.187;35317 B08448.170;35527 B08448.188;35572 B08448.172"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07252 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (369193) 33554432, degreeTerms% "07252 1;07254 -1;18954 -1;19910 -1;20149 -1;20297 -1;23534 -1;23581 -1;23785 -1;23853 -1;27475 -2;27647 -2;28545 -2;28798 -2;32342 -2;32438 -2;32864 -2;32980 -2;33088 -1;35025 -1;35266 -1;35317 -1;35464 -1;35488 -1;35527 -1;35572 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07254 B08448.204;18954 B08448.189;19910 B08448.143;20149 B08448.174;20297 B08448.144;23534 B08448.190;23581 B08448.147;23785 B08448.176;23853 B08448.148;27475 B08448.191;27647 B08448.151;28545 B08448.178;28798 B08448.152;32342 B08448.192;32438 B08448.155;32864 B08448.180;32980 B08448.156;27475 B08448.193;27647 B08448.159;28545 B08448.182;28798 B08448.160;32342 B08448.194;32438 B08448.163;32864 B08448.184;32980 B08448.164;33088 B08448.195;35025 B08448.167;35266 B08448.186;35317 B08448.168;35464 B08448.196;35488 B08448.171;35527 B08448.188;35572 B08448.172"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def row3 : WeightedRow := ⟨mkRat (369193) 33554432, degreeTerms% "07252 1;07254 -1;18954 -1;19910 -1;20149 -1;20297 -1;23534 -1;23581 -1;23785 -1;23853 -1;27475 -2;27647 -2;28545 -2;28798 -2;32342 -2;32438 -2;32864 -2;32980 -2;33088 -1;35025 -1;35266 -1;35317 -1;35464 -1;35488 -1;35527 -1;35572 -1"⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07252 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2409785) 33554432, degreeTerms% "07252 1;07253 -1;22082 -1;24564 -1;25165 -1;25248 -1;27475 -2;27647 -2;28545 -2;28798 -2;32342 -1;32438 -1;32864 -1;32980 -1;23613 -1;32527 -1;34785 -1;34814 -1;33088 -2;35025 -2;35266 -2;35317 -2;35464 -1;35488 -1;35527 -1;35572 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07253 B08448.201;22082 B08448.202;24564 B08448.149;25165 B08448.177;25248 B08448.150;27475 B08448.191;27647 B08448.151;28545 B08448.178;28798 B08448.152;27475 B08448.198;27647 B08448.153;28545 B08448.179;28798 B08448.154;32342 B08448.192;32438 B08448.155;32864 B08448.180;32980 B08448.156;23613 B08448.203;32527 B08448.165;34785 B08448.185;34814 B08448.166;33088 B08448.195;35025 B08448.167;35266 B08448.186;35317 B08448.168;33088 B08448.200;35025 B08448.169;35266 B08448.187;35317 B08448.170;35464 B08448.196;35488 B08448.171;35527 B08448.188;35572 B08448.172"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-2409785) 33554432, degreeTerms% "07252 1;07253 -1;22082 -1;24564 -1;25165 -1;25248 -1;27475 -2;27647 -2;28545 -2;28798 -2;32342 -1;32438 -1;32864 -1;32980 -1;23613 -1;32527 -1;34785 -1;34814 -1;33088 -2;35025 -2;35266 -2;35317 -2;35464 -1;35488 -1;35527 -1;35572 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07257 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-3515859) 33554432, degreeTerms% "07257 1;07262 -1;16824 -1;17490 -1;19913 -2;20299 -2;23582 -1;23855 -1;24566 -1;25249 -1;27651 -2;28800 -2;32439 -1;32982 -1;24582 -1;25256 -1;27667 -2;28816 -2;32446 -1;32990 -1;32526 -1;34818 -1;35029 -2;35322 -2;35491 -1;35573 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07262 B08448.140;16824 B08448.141;17490 B08448.142;19913 B08448.143;20299 B08448.144;19913 B08448.145;20299 B08448.146;23582 B08448.147;23855 B08448.148;24566 B08448.149;25249 B08448.150;27651 B08448.151;28800 B08448.152;27651 B08448.153;28800 B08448.154;32439 B08448.155;32982 B08448.156;24582 B08448.157;25256 B08448.158;27667 B08448.159;28816 B08448.160;27667 B08448.161;28816 B08448.162;32446 B08448.163;32990 B08448.164;32526 B08448.165;34818 B08448.166;35029 B08448.167;35322 B08448.168;35029 B08448.169;35322 B08448.170;35491 B08448.171;35573 B08448.172"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07257 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2413609) 33554432, degreeTerms% "07257 1;07261 -1;17281 -1;17490 -1;20151 -2;20299 -2;23787 -1;23855 -1;25166 -1;25249 -1;28547 -2;28800 -2;32866 -1;32982 -1;25174 -1;25256 -1;28563 -2;28816 -2;32874 -1;32990 -1;34787 -1;34818 -1;35271 -2;35322 -2;35528 -1;35573 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07261 B08448.140;17281 B08448.173;17490 B08448.142;20151 B08448.174;20299 B08448.144;20151 B08448.175;20299 B08448.146;23787 B08448.176;23855 B08448.148;25166 B08448.177;25249 B08448.150;28547 B08448.178;28800 B08448.152;28547 B08448.179;28800 B08448.154;32866 B08448.180;32982 B08448.156;25174 B08448.181;25256 B08448.158;28563 B08448.182;28816 B08448.160;28563 B08448.183;28816 B08448.162;32874 B08448.184;32990 B08448.164;34787 B08448.185;34818 B08448.166;35271 B08448.186;35322 B08448.168;35271 B08448.187;35322 B08448.170;35528 B08448.188;35573 B08448.172"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07257 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (360021) 67108864, degreeTerms% "07257 1;07260 -1;18956 -1;19913 -1;20151 -1;20299 -1;23535 -1;23582 -1;23787 -1;23855 -1;27479 -1;27651 -1;28547 -1;28800 -1;32343 -1;32439 -1;32866 -1;32982 -1;27487 -1;27667 -1;28563 -1;28816 -1;32350 -1;32446 -1;32874 -1;32990 -1;33087 -1;35029 -1;35271 -1;35322 -1;35467 -1;35491 -1;35528 -1;35573 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07260 B08448.204;18956 B08448.189;19913 B08448.143;20151 B08448.174;20299 B08448.144;23535 B08448.190;23582 B08448.147;23787 B08448.176;23855 B08448.148;27479 B08448.191;27651 B08448.151;28547 B08448.178;28800 B08448.152;32343 B08448.192;32439 B08448.155;32866 B08448.180;32982 B08448.156;27487 B08448.193;27667 B08448.159;28563 B08448.182;28816 B08448.160;32350 B08448.194;32446 B08448.163;32874 B08448.184;32990 B08448.164;33087 B08448.195;35029 B08448.167;35271 B08448.186;35322 B08448.168;35467 B08448.196;35491 B08448.171;35528 B08448.188;35573 B08448.172"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def row9 : WeightedRow := ⟨mkRat (360021) 67108864, degreeTerms% "07257 1;07260 -1;18956 -1;19913 -1;20151 -1;20299 -1;23535 -1;23582 -1;23787 -1;23855 -1;27479 -1;27651 -1;28547 -1;28800 -1;32343 -1;32439 -1;32866 -1;32982 -1;27487 -1;27667 -1;28563 -1;28816 -1;32350 -1;32446 -1;32874 -1;32990 -1;33087 -1;35029 -1;35271 -1;35322 -1;35467 -1;35491 -1;35528 -1;35573 -1"⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07257 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-828431) 8388608, degreeTerms% "07257 1;07259 -1;22080 -1;24566 -1;25166 -1;25249 -1;27479 -2;27651 -2;28547 -2;28800 -2;32343 -1;32439 -1;32866 -1;32982 -1;23612 -1;32526 -1;34787 -1;34818 -1;33087 -2;35029 -2;35271 -2;35322 -2;35467 -1;35491 -1;35528 -1;35573 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07259 B08448.140;22080 B08448.202;24566 B08448.149;25166 B08448.177;25249 B08448.150;27479 B08448.191;27651 B08448.151;28547 B08448.178;28800 B08448.152;27479 B08448.198;27651 B08448.153;28547 B08448.179;28800 B08448.154;32343 B08448.192;32439 B08448.155;32866 B08448.180;32982 B08448.156;23612 B08448.203;32526 B08448.165;34787 B08448.185;34818 B08448.166;33087 B08448.195;35029 B08448.167;35271 B08448.186;35322 B08448.168;33087 B08448.200;35029 B08448.169;35271 B08448.187;35322 B08448.170;35467 B08448.196;35491 B08448.171;35528 B08448.188;35573 B08448.172"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07257 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-222997) 16777216, degreeTerms% "07257 1;07258 -1;22098 -1;24582 -1;25174 -1;25256 -1;27487 -2;27667 -2;28563 -2;28816 -2;32350 -1;32446 -1;32874 -1;32990 -1;23612 -1;32526 -1;34787 -1;34818 -1;33087 -2;35029 -2;35271 -2;35322 -2;35467 -1;35491 -1;35528 -1;35573 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07258 B08448.140;22098 B08448.205;24582 B08448.157;25174 B08448.181;25256 B08448.158;27487 B08448.193;27667 B08448.159;28563 B08448.182;28816 B08448.160;27487 B08448.199;27667 B08448.161;28563 B08448.183;28816 B08448.162;32350 B08448.194;32446 B08448.163;32874 B08448.184;32990 B08448.164;23612 B08448.203;32526 B08448.165;34787 B08448.185;34818 B08448.166;33087 B08448.195;35029 B08448.167;35271 B08448.186;35322 B08448.168;33087 B08448.200;35029 B08448.169;35271 B08448.187;35322 B08448.170;35467 B08448.196;35491 B08448.171;35528 B08448.188;35573 B08448.172"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07263 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-982737) 33554432, degreeTerms% "07263 1;07268 -1;16825 -1;17491 -1;19914 -2;20300 -2;23583 -1;23856 -1;24568 -1;25251 -1;27652 -2;28801 -2;32440 -1;32983 -1;24580 -1;25255 -1;27666 -2;28815 -2;32445 -1;32989 -1;32529 -1;34819 -1;35030 -2;35323 -2;35492 -1;35574 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07268 B08448.140;16825 B08448.141;17491 B08448.142;19914 B08448.143;20300 B08448.144;19914 B08448.145;20300 B08448.146;23583 B08448.147;23856 B08448.148;24568 B08448.149;25251 B08448.150;27652 B08448.151;28801 B08448.152;27652 B08448.153;28801 B08448.154;32440 B08448.155;32983 B08448.156;24580 B08448.157;25255 B08448.158;27666 B08448.159;28815 B08448.160;27666 B08448.161;28815 B08448.162;32445 B08448.163;32989 B08448.164;32529 B08448.165;34819 B08448.166;35030 B08448.167;35323 B08448.168;35030 B08448.169;35323 B08448.170;35492 B08448.171;35574 B08448.172"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07263 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3778833) 67108864, degreeTerms% "07263 1;07267 -1;17282 -1;17491 -1;20152 -2;20300 -2;23788 -1;23856 -1;25168 -1;25251 -1;28548 -2;28801 -2;32867 -1;32983 -1;25172 -1;25255 -1;28562 -2;28815 -2;32873 -1;32989 -1;34788 -1;34819 -1;35272 -2;35323 -2;35529 -1;35574 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07267 B08448.140;17282 B08448.206;17491 B08448.142;20152 B08448.174;20300 B08448.144;20152 B08448.175;20300 B08448.146;23788 B08448.176;23856 B08448.148;25168 B08448.177;25251 B08448.150;28548 B08448.178;28801 B08448.152;28548 B08448.179;28801 B08448.154;32867 B08448.180;32983 B08448.156;25172 B08448.181;25255 B08448.158;28562 B08448.182;28815 B08448.160;28562 B08448.183;28815 B08448.162;32873 B08448.184;32989 B08448.164;34788 B08448.185;34819 B08448.166;35272 B08448.186;35323 B08448.168;35272 B08448.187;35323 B08448.170;35529 B08448.188;35574 B08448.172"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07263 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-112295) 4194304, degreeTerms% "07263 1;07266 -1;18957 -1;19914 -1;20152 -1;20300 -1;23536 -1;23583 -1;23788 -1;23856 -1;27480 -1;27652 -1;28548 -1;28801 -1;32344 -1;32440 -1;32867 -1;32983 -1;27486 -1;27666 -1;28562 -1;28815 -1;32349 -1;32445 -1;32873 -1;32989 -1;33090 -1;35030 -1;35272 -1;35323 -1;35468 -1;35492 -1;35529 -1;35574 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07266 B08448.204;18957 B08448.189;19914 B08448.143;20152 B08448.174;20300 B08448.144;23536 B08448.190;23583 B08448.147;23788 B08448.176;23856 B08448.148;27480 B08448.191;27652 B08448.151;28548 B08448.178;28801 B08448.152;32344 B08448.192;32440 B08448.155;32867 B08448.180;32983 B08448.156;27486 B08448.193;27666 B08448.159;28562 B08448.182;28815 B08448.160;32349 B08448.194;32445 B08448.163;32873 B08448.184;32989 B08448.164;33090 B08448.195;35030 B08448.167;35272 B08448.186;35323 B08448.168;35468 B08448.196;35492 B08448.171;35529 B08448.188;35574 B08448.172"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def row15 : WeightedRow := ⟨mkRat (-112295) 4194304, degreeTerms% "07263 1;07266 -1;18957 -1;19914 -1;20152 -1;20300 -1;23536 -1;23583 -1;23788 -1;23856 -1;27480 -1;27652 -1;28548 -1;28801 -1;32344 -1;32440 -1;32867 -1;32983 -1;27486 -1;27666 -1;28562 -1;28815 -1;32349 -1;32445 -1;32873 -1;32989 -1;33090 -1;35030 -1;35272 -1;35323 -1;35468 -1;35492 -1;35529 -1;35574 -1"⟩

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

end EN.Certificate.ReplayDegreeRows.Rows08608
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows08624

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07263 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-5700771) 67108864, degreeTerms% "07263 1;07265 -1;22083 -1;24568 -1;25168 -1;25251 -1;27480 -2;27652 -2;28548 -2;28801 -2;32344 -1;32440 -1;32867 -1;32983 -1;23614 -1;32529 -1;34788 -1;34819 -1;33090 -2;35030 -2;35272 -2;35323 -2;35468 -1;35492 -1;35529 -1;35574 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07265 B08448.140;22083 B08448.202;24568 B08448.149;25168 B08448.177;25251 B08448.150;27480 B08448.191;27652 B08448.151;28548 B08448.178;28801 B08448.152;27480 B08448.198;27652 B08448.153;28548 B08448.179;28801 B08448.154;32344 B08448.192;32440 B08448.155;32867 B08448.180;32983 B08448.156;23614 B08448.203;32529 B08448.165;34788 B08448.185;34819 B08448.166;33090 B08448.195;35030 B08448.167;35272 B08448.186;35323 B08448.168;33090 B08448.200;35030 B08448.169;35272 B08448.187;35323 B08448.170;35468 B08448.196;35492 B08448.171;35529 B08448.188;35574 B08448.172"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07263 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-5440939) 67108864, degreeTerms% "07263 1;07264 -1;22088 -1;24580 -1;25172 -1;25255 -1;27486 -2;27666 -2;28562 -2;28815 -2;32349 -1;32445 -1;32873 -1;32989 -1;23614 -1;32529 -1;34788 -1;34819 -1;33090 -2;35030 -2;35272 -2;35323 -2;35468 -1;35492 -1;35529 -1;35574 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07264 B08448.140;22088 B08448.205;24580 B08448.157;25172 B08448.181;25255 B08448.158;27486 B08448.193;27666 B08448.159;28562 B08448.182;28815 B08448.160;27486 B08448.199;27666 B08448.161;28562 B08448.183;28815 B08448.162;32349 B08448.194;32445 B08448.163;32873 B08448.184;32989 B08448.164;23614 B08448.203;32529 B08448.165;34788 B08448.185;34819 B08448.166;33090 B08448.195;35030 B08448.167;35272 B08448.186;35323 B08448.168;33090 B08448.200;35030 B08448.169;35272 B08448.187;35323 B08448.170;35468 B08448.196;35492 B08448.171;35529 B08448.188;35574 B08448.172"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex5 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07269 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-773247) 67108864, degreeTerms% "07269 1;07274 -1;16826 -1;17492 -1;19912 -2;20302 -2;23584 -1;23858 -1;24569 -1;25252 -1;27650 -2;28803 -2;32443 -1;32986 -1;24583 -1;25257 -1;27665 -2;28818 -2;32449 -1;32993 -1;32532 -1;34820 -1;35031 -2;35324 -2;35493 -1;35575 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07274 B08448.140;16826 B08448.141;17492 B08448.142;19912 B08448.143;20302 B08448.144;19912 B08448.145;20302 B08448.146;23584 B08448.147;23858 B08448.148;24569 B08448.149;25252 B08448.150;27650 B08448.151;28803 B08448.152;27650 B08448.153;28803 B08448.154;32443 B08448.155;32986 B08448.156;24583 B08448.157;25257 B08448.158;27665 B08448.159;28818 B08448.160;27665 B08448.161;28818 B08448.162;32449 B08448.163;32993 B08448.164;32532 B08448.165;34820 B08448.166;35031 B08448.167;35324 B08448.168;35031 B08448.169;35324 B08448.170;35493 B08448.171;35575 B08448.172"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07269 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-69771) 16777216, degreeTerms% "07269 1;07273 -1;17294 -1;17492 -1;20154 -2;20302 -2;23790 -1;23858 -1;25169 -1;25252 -1;28550 -2;28803 -2;32870 -1;32986 -1;25175 -1;25257 -1;28565 -2;28818 -2;32877 -1;32993 -1;34789 -1;34820 -1;35273 -2;35324 -2;35530 -1;35575 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07273 B08448.140;17294 B08448.173;17492 B08448.142;20154 B08448.174;20302 B08448.144;20154 B08448.175;20302 B08448.146;23790 B08448.176;23858 B08448.148;25169 B08448.177;25252 B08448.150;28550 B08448.178;28803 B08448.152;28550 B08448.179;28803 B08448.154;32870 B08448.180;32986 B08448.156;25175 B08448.181;25257 B08448.158;28565 B08448.182;28818 B08448.160;28565 B08448.183;28818 B08448.162;32877 B08448.184;32993 B08448.164;34789 B08448.185;34820 B08448.166;35273 B08448.186;35324 B08448.168;35273 B08448.187;35324 B08448.170;35530 B08448.188;35575 B08448.172"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07269 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-162173) 33554432, degreeTerms% "07269 1;07272 -1;18946 -1;19912 -1;20154 -1;20302 -1;23537 -1;23584 -1;23790 -1;23858 -1;27478 -1;27650 -1;28550 -1;28803 -1;32347 -1;32443 -1;32870 -1;32986 -1;27485 -1;27665 -1;28565 -1;28818 -1;32353 -1;32449 -1;32877 -1;32993 -1;33092 -1;35031 -1;35273 -1;35324 -1;35469 -1;35493 -1;35530 -1;35575 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07272 B08448.204;18946 B08448.189;19912 B08448.143;20154 B08448.174;20302 B08448.144;23537 B08448.190;23584 B08448.147;23790 B08448.176;23858 B08448.148;27478 B08448.191;27650 B08448.151;28550 B08448.178;28803 B08448.152;32347 B08448.192;32443 B08448.155;32870 B08448.180;32986 B08448.156;27485 B08448.193;27665 B08448.159;28565 B08448.182;28818 B08448.160;32353 B08448.194;32449 B08448.163;32877 B08448.184;32993 B08448.164;33092 B08448.195;35031 B08448.167;35273 B08448.186;35324 B08448.168;35469 B08448.196;35493 B08448.171;35530 B08448.188;35575 B08448.172"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def row5 : WeightedRow := ⟨mkRat (-162173) 33554432, degreeTerms% "07269 1;07272 -1;18946 -1;19912 -1;20154 -1;20302 -1;23537 -1;23584 -1;23790 -1;23858 -1;27478 -1;27650 -1;28550 -1;28803 -1;32347 -1;32443 -1;32870 -1;32986 -1;27485 -1;27665 -1;28565 -1;28818 -1;32353 -1;32449 -1;32877 -1;32993 -1;33092 -1;35031 -1;35273 -1;35324 -1;35469 -1;35493 -1;35530 -1;35575 -1"⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07269 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-869423) 67108864, degreeTerms% "07269 1;07271 -1;22085 -1;24569 -1;25169 -1;25252 -1;27478 -2;27650 -2;28550 -2;28803 -2;32347 -1;32443 -1;32870 -1;32986 -1;23616 -1;32532 -1;34789 -1;34820 -1;33092 -2;35031 -2;35273 -2;35324 -2;35469 -1;35493 -1;35530 -1;35575 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07271 B08448.140;22085 B08448.202;24569 B08448.149;25169 B08448.177;25252 B08448.150;27478 B08448.191;27650 B08448.151;28550 B08448.178;28803 B08448.152;27478 B08448.198;27650 B08448.153;28550 B08448.179;28803 B08448.154;32347 B08448.192;32443 B08448.155;32870 B08448.180;32986 B08448.156;23616 B08448.203;32532 B08448.165;34789 B08448.185;34820 B08448.166;33092 B08448.195;35031 B08448.167;35273 B08448.186;35324 B08448.168;33092 B08448.200;35031 B08448.169;35273 B08448.187;35324 B08448.170;35469 B08448.196;35493 B08448.171;35530 B08448.188;35575 B08448.172"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07269 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-898745) 67108864, degreeTerms% "07269 1;07270 -1;22100 -1;24583 -1;25175 -1;25257 -1;27485 -2;27665 -2;28565 -2;28818 -2;32353 -1;32449 -1;32877 -1;32993 -1;23616 -1;32532 -1;34789 -1;34820 -1;33092 -2;35031 -2;35273 -2;35324 -2;35469 -1;35493 -1;35530 -1;35575 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07270 B08448.140;22100 B08448.205;24583 B08448.157;25175 B08448.181;25257 B08448.158;27485 B08448.193;27665 B08448.159;28565 B08448.182;28818 B08448.160;27485 B08448.199;27665 B08448.161;28565 B08448.183;28818 B08448.162;32353 B08448.194;32449 B08448.163;32877 B08448.184;32993 B08448.164;23616 B08448.203;32532 B08448.165;34789 B08448.185;34820 B08448.166;33092 B08448.195;35031 B08448.167;35273 B08448.186;35324 B08448.168;33092 B08448.200;35031 B08448.169;35273 B08448.187;35324 B08448.170;35469 B08448.196;35493 B08448.171;35530 B08448.188;35575 B08448.172"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex5 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07275 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-7676901) 67108864, degreeTerms% "07275 1;07280 -1;16830 -1;17493 -1;19923 -2;20307 -2;23585 -1;23863 -1;24589 -1;25259 -1;27684 -2;28826 -2;32450 -1;33000 -1;24596 -1;25264 -1;27687 -2;28831 -2;32455 -1;33005 -1;32540 -1;34830 -1;35041 -2;35339 -2;35494 -1;35576 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07280 B08448.140;16830 B08448.141;17493 B08448.142;19923 B08448.143;20307 B08448.144;19923 B08448.145;20307 B08448.146;23585 B08448.147;23863 B08448.148;24589 B08448.149;25259 B08448.150;27684 B08448.151;28826 B08448.152;27684 B08448.153;28826 B08448.154;32450 B08448.155;33000 B08448.156;24596 B08448.157;25264 B08448.158;27687 B08448.159;28831 B08448.160;27687 B08448.161;28831 B08448.162;32455 B08448.163;33005 B08448.164;32540 B08448.165;34830 B08448.166;35041 B08448.167;35339 B08448.168;35041 B08448.169;35339 B08448.170;35494 B08448.171;35576 B08448.172"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07275 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-5312651) 67108864, degreeTerms% "07275 1;07279 -1;17277 -1;17493 -1;20159 -2;20307 -2;23795 -1;23863 -1;25177 -1;25259 -1;28573 -2;28826 -2;32884 -1;33000 -1;25186 -1;25264 -1;28578 -2;28831 -2;32889 -1;33005 -1;34793 -1;34830 -1;35288 -2;35339 -2;35531 -1;35576 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07279 B08448.140;17277 B08448.173;17493 B08448.142;20159 B08448.174;20307 B08448.144;20159 B08448.175;20307 B08448.146;23795 B08448.176;23863 B08448.148;25177 B08448.177;25259 B08448.150;28573 B08448.178;28826 B08448.152;28573 B08448.179;28826 B08448.154;32884 B08448.180;33000 B08448.156;25186 B08448.181;25264 B08448.158;28578 B08448.182;28831 B08448.160;28578 B08448.183;28831 B08448.162;32889 B08448.184;33005 B08448.164;34793 B08448.185;34830 B08448.166;35288 B08448.186;35339 B08448.168;35288 B08448.187;35339 B08448.170;35531 B08448.188;35576 B08448.172"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07275 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (652573) 16777216, degreeTerms% "07275 1;07278 -1;18960 -1;19923 -1;20159 -1;20307 -1;23539 -1;23585 -1;23795 -1;23863 -1;27504 -1;27684 -1;28573 -1;28826 -1;32354 -1;32450 -1;32884 -1;33000 -1;27507 -1;27687 -1;28578 -1;28831 -1;32359 -1;32455 -1;32889 -1;33005 -1;33103 -1;35041 -1;35288 -1;35339 -1;35470 -1;35494 -1;35531 -1;35576 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07278 B08448.204;18960 B08448.189;19923 B08448.143;20159 B08448.174;20307 B08448.144;23539 B08448.190;23585 B08448.147;23795 B08448.176;23863 B08448.148;27504 B08448.191;27684 B08448.151;28573 B08448.178;28826 B08448.152;32354 B08448.192;32450 B08448.155;32884 B08448.180;33000 B08448.156;27507 B08448.193;27687 B08448.159;28578 B08448.182;28831 B08448.160;32359 B08448.194;32455 B08448.163;32889 B08448.184;33005 B08448.164;33103 B08448.195;35041 B08448.167;35288 B08448.186;35339 B08448.168;35470 B08448.196;35494 B08448.171;35531 B08448.188;35576 B08448.172"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def row11 : WeightedRow := ⟨mkRat (652573) 16777216, degreeTerms% "07275 1;07278 -1;18960 -1;19923 -1;20159 -1;20307 -1;23539 -1;23585 -1;23795 -1;23863 -1;27504 -1;27684 -1;28573 -1;28826 -1;32354 -1;32450 -1;32884 -1;33000 -1;27507 -1;27687 -1;28578 -1;28831 -1;32359 -1;32455 -1;32889 -1;33005 -1;33103 -1;35041 -1;35288 -1;35339 -1;35470 -1;35494 -1;35531 -1;35576 -1"⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07275 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-4492169) 67108864, degreeTerms% "07275 1;07277 -1;22086 -1;24589 -1;25177 -1;25259 -1;27504 -2;27684 -2;28573 -2;28826 -2;32354 -1;32450 -1;32884 -1;33000 -1;23617 -1;32540 -1;34793 -1;34830 -1;33103 -2;35041 -2;35288 -2;35339 -2;35470 -1;35494 -1;35531 -1;35576 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07277 B08448.140;22086 B08448.202;24589 B08448.149;25177 B08448.177;25259 B08448.150;27504 B08448.191;27684 B08448.151;28573 B08448.178;28826 B08448.152;27504 B08448.198;27684 B08448.153;28573 B08448.179;28826 B08448.154;32354 B08448.192;32450 B08448.155;32884 B08448.180;33000 B08448.156;23617 B08448.203;32540 B08448.165;34793 B08448.185;34830 B08448.166;33103 B08448.195;35041 B08448.167;35288 B08448.186;35339 B08448.168;33103 B08448.200;35041 B08448.169;35288 B08448.187;35339 B08448.170;35470 B08448.196;35494 B08448.171;35531 B08448.188;35576 B08448.172"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex4 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07275 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5184577) 67108864, degreeTerms% "07275 1;07276 -1;22101 -1;24596 -1;25186 -1;25264 -1;27507 -2;27687 -2;28578 -2;28831 -2;32359 -1;32455 -1;32889 -1;33005 -1;23617 -1;32540 -1;34793 -1;34830 -1;33103 -2;35041 -2;35288 -2;35339 -2;35470 -1;35494 -1;35531 -1;35576 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07276 B08448.140;22101 B08448.205;24596 B08448.157;25186 B08448.181;25264 B08448.158;27507 B08448.193;27687 B08448.159;28578 B08448.182;28831 B08448.160;27507 B08448.199;27687 B08448.161;28578 B08448.183;28831 B08448.162;32359 B08448.194;32455 B08448.163;32889 B08448.184;33005 B08448.164;23617 B08448.203;32540 B08448.165;34793 B08448.185;34830 B08448.166;33103 B08448.195;35041 B08448.167;35288 B08448.186;35339 B08448.168;33103 B08448.200;35041 B08448.169;35288 B08448.187;35339 B08448.170;35470 B08448.196;35494 B08448.171;35531 B08448.188;35576 B08448.172"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex5 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07281 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-304861) 16777216, degreeTerms% "07281 1;07285 -1;16831 -1;17494 -1;19924 -2;20308 -2;23586 -1;23864 -1;24591 -2;25261 -2;27685 -4;28827 -4;32451 -2;33001 -2;32541 -1;34831 -1;35042 -2;35340 -2;35495 -1;35577 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07285 B08448.140;16831 B08448.141;17494 B08448.142;19924 B08448.143;20308 B08448.144;19924 B08448.145;20308 B08448.146;23586 B08448.147;23864 B08448.148;24591 B08448.149;25261 B08448.150;27685 B08448.151;28827 B08448.152;27685 B08448.153;28827 B08448.154;32451 B08448.155;33001 B08448.156;24591 B08448.157;25261 B08448.158;27685 B08448.159;28827 B08448.160;27685 B08448.161;28827 B08448.162;32451 B08448.163;33001 B08448.164;32541 B08448.165;34831 B08448.166;35042 B08448.167;35340 B08448.168;35042 B08448.169;35340 B08448.170;35495 B08448.171;35577 B08448.172"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨926, (1, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v07281 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3639105) 67108864, degreeTerms% "07281 1;07284 -1;17278 -1;17494 -1;20160 -2;20308 -2;23796 -1;23864 -1;25179 -2;25261 -2;28574 -4;28827 -4;32885 -2;33001 -2;34794 -1;34831 -1;35289 -2;35340 -2;35532 -1;35577 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "07284 B08448.140;17278 B08448.173;17494 B08448.142;20160 B08448.174;20308 B08448.144;20160 B08448.175;20308 B08448.146;23796 B08448.176;23864 B08448.148;25179 B08448.177;25261 B08448.150;28574 B08448.178;28827 B08448.152;28574 B08448.179;28827 B08448.154;32885 B08448.180;33001 B08448.156;25179 B08448.181;25261 B08448.158;28574 B08448.182;28827 B08448.160;28574 B08448.183;28827 B08448.162;32885 B08448.184;33001 B08448.164;34794 B08448.185;34831 B08448.166;35289 B08448.186;35340 B08448.168;35289 B08448.187;35340 B08448.170;35532 B08448.188;35577 B08448.172"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00926.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows08624
end
