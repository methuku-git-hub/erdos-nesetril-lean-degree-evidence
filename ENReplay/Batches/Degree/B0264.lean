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
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows16896
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P026
public import ENReplay.Keys.P044
public import ENReplay.Keys.P050
public import ENReplay.Keys.P055
public import ENReplay.Keys.P059
public import ENReplay.Keys.P061
public import ENReplay.Keys.P067
public import ENReplay.Keys.P069
public import ENReplay.Keys.P073
public import ENReplay.Keys.P074
public import ENReplay.Keys.P075
public import ENReplay.Keys.P076
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101
public import ENReplay.Keys.P027
public import ENReplay.Keys.P060
public import ENReplay.Keys.P068
public import ENReplay.Keys.P070
public import ENReplay.Keys.P045
public import ENReplay.Keys.P051
public import ENReplay.Keys.P056
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows16896

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14649 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (128945) 8388608, degreeTerms% "14649 1;14650 -1;26312 -1;29999 -1;33367 -1;36251 -1;37230 -1;41186 -1;41236 -1;42454 -1;30022 -1;36276 -1;41263 -1;42478 -1;41254 -1;45781 -1;46388 -1;46609 -1;33373 -1;41243 -2;45126 -1;45800 -2;46364 -1;46629 -1;36281 -1;42501 -2;45809 -1;46651 -2;46659 -1;47346 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14650 B16896.0;26312 B16896.1;29999 B16896.2;33367 B16896.3;36251 B16896.4;37230 B16896.5;41186 B16896.6;41236 B16896.7;42454 B16896.8;30022 B16896.9;36276 B16896.10;41263 B16896.11;42478 B16896.12;41254 B16896.13;45781 B16896.14;46388 B16896.15;46609 B16896.16;33373 B16896.17;41243 B16896.18;45126 B16896.19;45800 B16896.20;41243 B16896.21;46364 B16896.22;45800 B16896.23;46629 B16896.24;36281 B16896.25;42501 B16896.26;45809 B16896.27;46651 B16896.28;42501 B16896.29;46659 B16896.30;46651 B16896.31;47346 B16896.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14649 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (573465) 33554432, degreeTerms% "14649 1;14652 -1;26282 -1;33336 -1;29988 -1;36267 -1;37230 -1;41186 -2;41236 -1;42454 -2;33353 -1;45108 -1;41198 -1;45774 -1;41254 -1;45781 -2;46388 -1;46609 -2;29999 -1;36251 -1;41243 -1;46364 -1;45800 -1;46629 -1;36276 -1;42478 -1;42501 -1;46659 -1;46651 -1;47346 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14652 B16896.0;26282 B16896.33;29988 B16896.34;29999 B16896.2;36251 B16896.4;33336 B16896.35;36267 B16896.36;41186 B16896.6;42454 B16896.8;33353 B16896.37;41198 B16896.38;36276 B16896.10;42478 B16896.12;45108 B16896.39;45774 B16896.40;45781 B16896.14;46609 B16896.16;37230 B16896.41;41236 B16896.42;41243 B16896.18;45800 B16896.20;41186 B16896.43;42454 B16896.44;46364 B16896.22;46629 B16896.24;41254 B16896.45;46388 B16896.46;42501 B16896.26;46651 B16896.28;45781 B16896.47;46609 B16896.48;46659 B16896.30;47346 B16896.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14649 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (385867) 33554432, degreeTerms% "14649 1;14651 -1;26315 -1;33353 -2;37245 -1;41198 -2;30022 -2;36276 -2;41263 -2;42478 -2;45108 -1;45774 -1;41254 -2;45781 -2;46388 -2;46609 -2;36281 -1;42501 -2;45809 -1;46651 -2;46659 -1;47346 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14651 B16896.49;26315 B16896.50;33353 B16896.37;37245 B16896.51;41198 B16896.38;30022 B16896.9;36276 B16896.10;41263 B16896.11;42478 B16896.12;33353 B16896.52;45108 B16896.39;41198 B16896.53;45774 B16896.40;41254 B16896.13;45781 B16896.14;46388 B16896.15;46609 B16896.16;30022 B16896.54;41254 B16896.45;41263 B16896.55;46388 B16896.46;36281 B16896.25;42501 B16896.26;45809 B16896.27;46651 B16896.28;36276 B16896.56;45781 B16896.47;42478 B16896.57;46609 B16896.48;42501 B16896.29;46659 B16896.30;46651 B16896.31;47346 B16896.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14649 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (128945) 8388608, degreeTerms% "14649 1;14650 -1;26312 -1;37230 -1;33367 -1;41236 -1;33373 -1;41243 -2;45126 -1;45800 -2;29999 -1;41186 -1;36251 -1;42454 -1;46364 -1;46629 -1;30022 -1;41254 -1;41263 -1;46388 -1;36281 -1;42501 -2;45809 -1;46651 -2;36276 -1;45781 -1;42478 -1;46609 -1;46659 -1;47346 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14650 B16896.0;26312 B16896.1;29999 B16896.2;33367 B16896.3;36251 B16896.4;37230 B16896.5;41186 B16896.6;41236 B16896.7;42454 B16896.8;30022 B16896.9;36276 B16896.10;41263 B16896.11;42478 B16896.12;41254 B16896.13;45781 B16896.14;46388 B16896.15;46609 B16896.16;33373 B16896.17;41243 B16896.18;45126 B16896.19;45800 B16896.20;41243 B16896.21;46364 B16896.22;45800 B16896.23;46629 B16896.24;36281 B16896.25;42501 B16896.26;45809 B16896.27;46651 B16896.28;42501 B16896.29;46659 B16896.30;46651 B16896.31;47346 B16896.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14654 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (139999) 67108864, degreeTerms% "14654 1;14658 -1;26283 -1;29989 -2;36252 -1;33338 -2;36269 -2;41187 -2;42456 -2;45109 -1;45775 -2;46610 -1;37231 -1;41237 -2;45802 -1;41194 -2;42466 -2;46367 -2;46632 -2;45790 -1;46621 -2;47347 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14658 B16896.49;26283 B16896.33;29989 B16896.34;29989 B16896.2;36252 B16896.4;33338 B16896.35;36269 B16896.36;41187 B16896.6;42456 B16896.8;33338 B16896.37;41187 B16896.38;36269 B16896.10;42456 B16896.12;45109 B16896.39;45775 B16896.40;45775 B16896.14;46610 B16896.16;37231 B16896.41;41237 B16896.42;41237 B16896.18;45802 B16896.20;41194 B16896.43;42466 B16896.44;46367 B16896.22;46632 B16896.24;41194 B16896.45;46367 B16896.46;42466 B16896.58;46632 B16896.28;45790 B16896.47;46621 B16896.48;46621 B16896.30;47347 B16896.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14654 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (204431) 16777216, degreeTerms% "14654 1;14657 -1;26305 -1;29989 -1;33368 -1;36252 -1;29998 -1;36269 -1;41242 -2;42456 -2;37239 -1;41187 -1;41205 -1;45775 -1;46389 -1;46610 -1;33370 -1;41237 -1;45127 -1;45802 -1;36259 -1;42466 -1;45803 -2;46632 -2;41248 -1;46367 -1;42486 -1;46621 -1;46652 -1;47347 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14657 B16896.59;26305 B16896.60;29989 B16896.34;33368 B16896.3;36252 B16896.4;29998 B16896.61;36269 B16896.36;41242 B16896.7;42456 B16896.8;37239 B16896.62;41187 B16896.38;41242 B16896.11;42456 B16896.12;41205 B16896.53;45775 B16896.40;46389 B16896.15;46610 B16896.16;33370 B16896.63;41237 B16896.42;45127 B16896.19;45802 B16896.20;36259 B16896.64;42466 B16896.44;45803 B16896.23;46632 B16896.24;41248 B16896.55;46367 B16896.46;45803 B16896.27;46632 B16896.28;42486 B16896.57;46621 B16896.48;46652 B16896.31;47347 B16896.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14654 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (204431) 16777216, degreeTerms% "14654 1;14657 -1;26305 -1;29989 -1;33368 -1;36252 -1;37239 -1;41187 -1;41242 -2;42456 -2;29998 -1;36269 -1;41205 -1;45775 -1;46389 -1;46610 -1;33370 -1;41237 -1;45127 -1;45802 -1;41248 -1;46367 -1;45803 -2;46632 -2;36259 -1;42466 -1;42486 -1;46621 -1;46652 -1;47347 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14657 B16896.59;26305 B16896.60;29989 B16896.34;33368 B16896.3;36252 B16896.4;29998 B16896.61;36269 B16896.36;41242 B16896.7;42456 B16896.8;37239 B16896.62;41187 B16896.38;41242 B16896.11;42456 B16896.12;41205 B16896.53;45775 B16896.40;46389 B16896.15;46610 B16896.16;33370 B16896.63;41237 B16896.42;45127 B16896.19;45802 B16896.20;36259 B16896.64;42466 B16896.44;45803 B16896.23;46632 B16896.24;41248 B16896.55;46367 B16896.46;45803 B16896.27;46632 B16896.28;42486 B16896.57;46621 B16896.48;46652 B16896.31;47347 B16896.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14654 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (254635) 16777216, degreeTerms% "14654 1;14656 -1;26291 -1;33338 -1;29998 -1;36269 -1;37239 -1;41187 -1;41242 -1;42456 -1;33355 -1;45109 -1;41205 -2;45775 -2;46389 -1;46610 -1;30007 -1;41194 -1;36259 -1;42466 -1;41248 -1;46367 -1;45803 -1;46632 -1;36278 -1;45790 -1;42486 -2;46621 -2;46652 -1;47347 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14656 B16896.59;26291 B16896.65;33338 B16896.35;29998 B16896.61;36269 B16896.36;37239 B16896.5;41187 B16896.6;41242 B16896.7;42456 B16896.8;33355 B16896.52;45109 B16896.39;41205 B16896.53;45775 B16896.40;41205 B16896.13;45775 B16896.14;46389 B16896.15;46610 B16896.16;30007 B16896.66;41194 B16896.43;36259 B16896.64;42466 B16896.44;41248 B16896.21;46367 B16896.22;45803 B16896.23;46632 B16896.24;36278 B16896.56;45790 B16896.47;42486 B16896.57;46621 B16896.48;42486 B16896.67;46621 B16896.30;46652 B16896.31;47347 B16896.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14654 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (254635) 16777216, degreeTerms% "14654 1;14656 -1;26291 -1;33338 -1;37239 -1;41187 -1;29998 -1;36269 -1;41242 -1;42456 -1;33355 -1;45109 -1;41205 -2;45775 -2;46389 -1;46610 -1;30007 -1;41194 -1;41248 -1;46367 -1;36259 -1;42466 -1;45803 -1;46632 -1;36278 -1;45790 -1;42486 -2;46621 -2;46652 -1;47347 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14656 B16896.59;26291 B16896.65;33338 B16896.35;29998 B16896.61;36269 B16896.36;37239 B16896.5;41187 B16896.6;41242 B16896.7;42456 B16896.8;33355 B16896.52;45109 B16896.39;41205 B16896.53;45775 B16896.40;41205 B16896.13;45775 B16896.14;46389 B16896.15;46610 B16896.16;30007 B16896.66;41194 B16896.43;36259 B16896.64;42466 B16896.44;41248 B16896.21;46367 B16896.22;45803 B16896.23;46632 B16896.24;36278 B16896.56;45790 B16896.47;42486 B16896.57;46621 B16896.48;42486 B16896.67;46621 B16896.30;46652 B16896.31;47347 B16896.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14654 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2108819) 33554432, degreeTerms% "14654 1;14655 -1;26313 -1;37231 -1;33370 -2;41237 -2;45127 -1;45802 -1;30007 -2;41194 -2;36259 -2;42466 -2;41248 -2;46367 -2;45803 -2;46632 -2;36278 -1;45790 -1;42486 -2;46621 -2;46652 -1;47347 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14655 B16896.49;26313 B16896.68;37231 B16896.41;33370 B16896.63;41237 B16896.42;33370 B16896.17;41237 B16896.18;45127 B16896.19;45802 B16896.20;30007 B16896.66;41194 B16896.43;36259 B16896.64;42466 B16896.44;41248 B16896.21;46367 B16896.22;45803 B16896.23;46632 B16896.24;30007 B16896.69;41194 B16896.45;41248 B16896.55;46367 B16896.46;36259 B16896.25;42466 B16896.58;45803 B16896.27;46632 B16896.28;36278 B16896.56;45790 B16896.47;42486 B16896.57;46621 B16896.48;42486 B16896.67;46621 B16896.30;46652 B16896.31;47347 B16896.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14659 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-848805) 33554432, degreeTerms% "14659 1;14665 -1;26284 -1;29990 -1;30000 -1;36253 -1;33337 -1;36268 -1;41188 -1;42457 -1;33344 -1;41199 -1;36272 -1;42479 -1;45110 -1;45776 -1;45783 -1;46611 -1;37226 -1;41229 -1;41230 -1;45801 -1;41190 -1;42462 -1;46365 -1;46631 -1;41232 -1;46374 -1;42496 -1;46645 -1;45785 -1;46617 -1;46650 -1;47348 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14665 B16896.49;26284 B16896.33;29990 B16896.34;30000 B16896.2;36253 B16896.4;33337 B16896.35;36268 B16896.36;41188 B16896.6;42457 B16896.8;33344 B16896.37;41199 B16896.38;36272 B16896.10;42479 B16896.12;45110 B16896.39;45776 B16896.40;45783 B16896.14;46611 B16896.16;37226 B16896.41;41229 B16896.42;41230 B16896.18;45801 B16896.20;41190 B16896.43;42462 B16896.44;46365 B16896.22;46631 B16896.24;41232 B16896.45;46374 B16896.46;42496 B16896.26;46645 B16896.28;45785 B16896.47;46617 B16896.48;46650 B16896.70;47348 B16896.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14659 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (560455) 67108864, degreeTerms% "14659 1;14664 -1;26304 -1;29990 -1;33369 -1;36253 -1;29996 -1;36268 -1;41241 -1;42457 -1;37246 -1;41199 -1;41262 -1;42479 -1;41207 -1;45776 -1;46392 -1;46611 -1;33350 -1;41229 -1;45121 -1;45801 -1;36257 -1;42462 -1;45796 -1;46631 -1;41218 -1;46374 -1;45798 -1;46645 -1;42480 -1;46617 -1;46626 -1;47348 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14664 B16896.49;26304 B16896.60;29990 B16896.34;33369 B16896.3;36253 B16896.4;29996 B16896.61;36268 B16896.36;41241 B16896.7;42457 B16896.8;37246 B16896.51;41199 B16896.38;41262 B16896.11;42479 B16896.12;41207 B16896.53;45776 B16896.40;46392 B16896.15;46611 B16896.16;33350 B16896.71;41229 B16896.42;45121 B16896.72;45801 B16896.20;36257 B16896.64;42462 B16896.44;45796 B16896.73;46631 B16896.24;41218 B16896.55;46374 B16896.46;45798 B16896.74;46645 B16896.28;42480 B16896.57;46617 B16896.48;46626 B16896.31;47348 B16896.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14659 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (462881) 33554432, degreeTerms% "14659 1;14663 -1;26308 -1;30000 -1;33369 -1;36253 -1;37238 -1;41188 -1;41241 -1;42457 -1;30021 -1;36272 -1;41262 -1;42479 -1;41256 -1;45783 -1;46392 -1;46611 -1;33352 -1;41230 -1;45121 -1;45801 -1;41213 -1;46365 -1;45796 -1;46631 -1;36275 -1;42496 -1;45798 -1;46645 -1;42491 -1;46650 -1;46626 -1;47348 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14663 B16896.49;26308 B16896.1;30000 B16896.2;33369 B16896.3;36253 B16896.4;37238 B16896.5;41188 B16896.6;41241 B16896.7;42457 B16896.8;30021 B16896.9;36272 B16896.10;41262 B16896.11;42479 B16896.12;41256 B16896.13;45783 B16896.14;46392 B16896.15;46611 B16896.16;33352 B16896.75;41230 B16896.18;45121 B16896.72;45801 B16896.20;41213 B16896.21;46365 B16896.22;45796 B16896.73;46631 B16896.24;36275 B16896.76;42496 B16896.26;45798 B16896.74;46645 B16896.28;42491 B16896.29;46650 B16896.70;46626 B16896.31;47348 B16896.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14659 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (320009) 33554432, degreeTerms% "14659 1;14662 -1;26289 -1;33337 -1;29996 -1;36268 -1;37238 -1;41188 -1;41241 -1;42457 -1;33359 -1;45110 -1;41207 -1;45776 -1;41256 -1;45783 -1;46392 -1;46611 -1;30002 -1;41190 -1;36257 -1;42462 -1;41213 -1;46365 -1;45796 -1;46631 -1;36264 -1;45785 -1;42480 -1;46617 -1;42491 -1;46650 -1;46626 -1;47348 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14662 B16896.49;26289 B16896.65;33337 B16896.35;29996 B16896.61;36268 B16896.36;37238 B16896.5;41188 B16896.6;41241 B16896.7;42457 B16896.8;33359 B16896.52;45110 B16896.39;41207 B16896.53;45776 B16896.40;41256 B16896.13;45783 B16896.14;46392 B16896.15;46611 B16896.16;30002 B16896.66;41190 B16896.43;36257 B16896.64;42462 B16896.44;41213 B16896.21;46365 B16896.22;45796 B16896.73;46631 B16896.24;36264 B16896.56;45785 B16896.47;42480 B16896.57;46617 B16896.48;42491 B16896.29;46650 B16896.70;46626 B16896.31;47348 B16896.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14659 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (93843) 33554432, degreeTerms% "14659 1;14661 -1;26311 -1;33344 -1;37246 -1;41199 -1;30021 -1;36272 -1;41262 -1;42479 -1;33359 -1;45110 -1;41207 -1;45776 -1;41256 -1;45783 -1;46392 -1;46611 -1;30013 -1;41232 -1;41218 -1;46374 -1;36275 -1;42496 -1;45798 -1;46645 -1;36264 -1;45785 -1;42480 -1;46617 -1;42491 -1;46650 -1;46626 -1;47348 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14661 B16896.49;26311 B16896.77;33344 B16896.37;37246 B16896.51;41199 B16896.38;30021 B16896.9;36272 B16896.10;41262 B16896.11;42479 B16896.12;33359 B16896.52;45110 B16896.39;41207 B16896.53;45776 B16896.40;41256 B16896.13;45783 B16896.14;46392 B16896.15;46611 B16896.16;30013 B16896.54;41232 B16896.45;41218 B16896.55;46374 B16896.46;36275 B16896.76;42496 B16896.26;45798 B16896.74;46645 B16896.28;36264 B16896.56;45785 B16896.47;42480 B16896.57;46617 B16896.48;42491 B16896.29;46650 B16896.70;46626 B16896.31;47348 B16896.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14659 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (46587) 4194304, degreeTerms% "14659 1;14660 -1;26296 -1;37226 -1;33350 -1;41229 -1;33352 -1;41230 -1;45121 -1;45801 -1;30002 -1;41190 -1;36257 -1;42462 -1;41213 -1;46365 -1;45796 -1;46631 -1;30013 -1;41232 -1;41218 -1;46374 -1;36275 -1;42496 -1;45798 -1;46645 -1;36264 -1;45785 -1;42480 -1;46617 -1;42491 -1;46650 -1;46626 -1;47348 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14660 B16896.49;26296 B16896.68;37226 B16896.41;33350 B16896.71;41229 B16896.42;33352 B16896.75;41230 B16896.18;45121 B16896.72;45801 B16896.20;30002 B16896.66;41190 B16896.43;36257 B16896.64;42462 B16896.44;41213 B16896.21;46365 B16896.22;45796 B16896.73;46631 B16896.24;30013 B16896.54;41232 B16896.45;41218 B16896.55;46374 B16896.46;36275 B16896.76;42496 B16896.26;45798 B16896.74;46645 B16896.28;36264 B16896.56;45785 B16896.47;42480 B16896.57;46617 B16896.48;42491 B16896.29;46650 B16896.70;46626 B16896.31;47348 B16896.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows16896
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16912

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14666 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (907951) 67108864, degreeTerms% "14666 1;14669 -1;26286 -1;29992 -1;29994 -1;36254 -2;33340 -1;41191 -1;42458 -1;33357 -1;41202 -2;36256 -1;42461 -2;45114 -1;45777 -2;45784 -1;46612 -2;37236 -1;41203 -1;41197 -1;46368 -1;41257 -1;46390 -1;42484 -1;46615 -2;45789 -1;46655 -1;47349 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14669 B16896.78;26286 B16896.33;29992 B16896.34;29994 B16896.79;36254 B16896.4;33340 B16896.35;36254 B16896.36;41191 B16896.6;42458 B16896.8;33357 B16896.37;41202 B16896.38;36256 B16896.10;42461 B16896.80;45114 B16896.39;45777 B16896.40;45784 B16896.14;46612 B16896.16;37236 B16896.41;41202 B16896.42;41203 B16896.18;45777 B16896.20;41197 B16896.43;42461 B16896.44;46368 B16896.22;46612 B16896.24;41257 B16896.45;46390 B16896.46;42484 B16896.26;46615 B16896.28;45789 B16896.47;46615 B16896.48;46655 B16896.30;47349 B16896.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14666 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (907951) 67108864, degreeTerms% "14666 1;14669 -1;26286 -1;29992 -1;33340 -1;36254 -2;29994 -1;41191 -1;42458 -1;37236 -1;41202 -2;41197 -1;42461 -2;41203 -1;45777 -2;46368 -1;46612 -2;33357 -1;45114 -1;36256 -1;45784 -1;41257 -1;46390 -1;45789 -1;46615 -2;42484 -1;46655 -1;47349 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14669 B16896.78;26286 B16896.33;29992 B16896.34;29994 B16896.79;36254 B16896.4;33340 B16896.35;36254 B16896.36;41191 B16896.6;42458 B16896.8;33357 B16896.37;41202 B16896.38;36256 B16896.10;42461 B16896.80;45114 B16896.39;45777 B16896.40;45784 B16896.14;46612 B16896.16;37236 B16896.41;41202 B16896.42;41203 B16896.18;45777 B16896.20;41197 B16896.43;42461 B16896.44;46368 B16896.22;46612 B16896.24;41257 B16896.45;46390 B16896.46;42484 B16896.26;46615 B16896.28;45789 B16896.47;46615 B16896.48;46655 B16896.30;47349 B16896.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14666 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (330149) 33554432, degreeTerms% "14666 1;14668 -1;26288 -1;29994 -1;33340 -1;36254 -1;37233 -1;41191 -2;42458 -1;30006 -1;36256 -1;41197 -1;42461 -1;41245 -2;45784 -2;46368 -2;46612 -2;33360 -1;41203 -1;45114 -1;45777 -1;36280 -1;42484 -1;45789 -1;46615 -1;42502 -1;46655 -2;47349 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14668 B16896.78;26288 B16896.1;29994 B16896.79;33340 B16896.3;36254 B16896.4;37233 B16896.81;41191 B16896.6;41191 B16896.7;42458 B16896.8;30006 B16896.9;36256 B16896.10;41197 B16896.11;42461 B16896.80;41245 B16896.13;45784 B16896.14;46368 B16896.82;46612 B16896.16;33360 B16896.17;41203 B16896.18;45114 B16896.19;45777 B16896.20;41245 B16896.21;46368 B16896.22;45784 B16896.23;46612 B16896.24;36280 B16896.25;42484 B16896.26;45789 B16896.27;46615 B16896.28;42502 B16896.67;46655 B16896.30;46655 B16896.31;47349 B16896.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14666 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (330149) 33554432, degreeTerms% "14666 1;14668 -1;26288 -1;33340 -1;29994 -1;36254 -1;37233 -1;41191 -2;42458 -1;33360 -1;45114 -1;41203 -1;45777 -1;41245 -2;45784 -2;46368 -2;46612 -2;30006 -1;41197 -1;36256 -1;42461 -1;36280 -1;45789 -1;42484 -1;46615 -1;42502 -1;46655 -2;47349 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14668 B16896.78;26288 B16896.1;29994 B16896.79;33340 B16896.3;36254 B16896.4;37233 B16896.81;41191 B16896.6;41191 B16896.7;42458 B16896.8;30006 B16896.9;36256 B16896.10;41197 B16896.11;42461 B16896.80;41245 B16896.13;45784 B16896.14;46368 B16896.82;46612 B16896.16;33360 B16896.17;41203 B16896.18;45114 B16896.19;45777 B16896.20;41245 B16896.21;46368 B16896.22;45784 B16896.23;46612 B16896.24;36280 B16896.25;42484 B16896.26;45789 B16896.27;46615 B16896.28;42502 B16896.67;46655 B16896.30;46655 B16896.31;47349 B16896.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14666 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-132317) 67108864, degreeTerms% "14666 1;14667 -1;26314 -1;33357 -1;37236 -1;41202 -1;30006 -1;36256 -1;41197 -1;42461 -1;33360 -1;45114 -1;41203 -1;45777 -1;41245 -1;45784 -1;46368 -1;46612 -1;30023 -1;41257 -2;46390 -1;36280 -2;42484 -2;45789 -2;46615 -2;42502 -1;46655 -2;47349 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14667 B16896.78;26314 B16896.50;33357 B16896.37;37236 B16896.51;41202 B16896.38;30006 B16896.9;36256 B16896.10;41197 B16896.11;42461 B16896.80;33360 B16896.52;45114 B16896.39;41203 B16896.53;45777 B16896.40;41245 B16896.13;45784 B16896.14;46368 B16896.82;46612 B16896.16;30023 B16896.69;41257 B16896.45;41257 B16896.55;46390 B16896.46;36280 B16896.25;42484 B16896.26;45789 B16896.27;46615 B16896.28;36280 B16896.56;45789 B16896.47;42484 B16896.57;46615 B16896.48;42502 B16896.67;46655 B16896.30;46655 B16896.31;47349 B16896.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14666 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-132317) 67108864, degreeTerms% "14666 1;14667 -1;26314 -1;37236 -1;33357 -1;41202 -1;33360 -1;41203 -1;45114 -1;45777 -1;30006 -1;41197 -1;36256 -1;42461 -1;41245 -1;46368 -1;45784 -1;46612 -1;30023 -1;41257 -2;46390 -1;36280 -2;42484 -2;45789 -2;46615 -2;42502 -1;46655 -2;47349 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14667 B16896.78;26314 B16896.50;33357 B16896.37;37236 B16896.51;41202 B16896.38;30006 B16896.9;36256 B16896.10;41197 B16896.11;42461 B16896.80;33360 B16896.52;45114 B16896.39;41203 B16896.53;45777 B16896.40;41245 B16896.13;45784 B16896.14;46368 B16896.82;46612 B16896.16;30023 B16896.69;41257 B16896.45;41257 B16896.55;46390 B16896.46;36280 B16896.25;42484 B16896.26;45789 B16896.27;46615 B16896.28;36280 B16896.56;45789 B16896.47;42484 B16896.57;46615 B16896.48;42502 B16896.67;46655 B16896.30;46655 B16896.31;47349 B16896.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14670 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (29043) 8388608, degreeTerms% "14670 1;14673 -1;26287 -1;29993 -1;30005 -1;36255 -1;33341 -1;36262 -1;41196 -2;42460 -2;33347 -1;41201 -1;36274 -1;42482 -1;45112 -1;45778 -1;45788 -2;46614 -2;37237 -1;41212 -1;41247 -1;45794 -1;46369 -1;46623 -1;41215 -1;46377 -1;42493 -1;46647 -1;46628 -1;47350 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14673 B16896.0;26287 B16896.33;29993 B16896.34;30005 B16896.2;36255 B16896.4;33341 B16896.35;36262 B16896.36;41196 B16896.6;42460 B16896.8;33347 B16896.83;41201 B16896.38;36274 B16896.84;42482 B16896.12;45112 B16896.39;45778 B16896.40;45788 B16896.14;46614 B16896.16;37237 B16896.41;41212 B16896.42;41247 B16896.18;45794 B16896.20;41196 B16896.43;42460 B16896.44;46369 B16896.22;46623 B16896.24;41215 B16896.45;46377 B16896.85;42493 B16896.58;46647 B16896.86;45788 B16896.47;46614 B16896.48;46628 B16896.30;47350 B16896.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14670 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (76635) 33554432, degreeTerms% "14670 1;14674 -1;26294 -1;29993 -2;33349 -2;36255 -2;36262 -1;41212 -2;42460 -2;37228 -1;41201 -2;41235 -2;42482 -2;45778 -1;46377 -2;46614 -2;45120 -1;45794 -2;46623 -1;45807 -1;46647 -2;47350 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14674 B16896.49;26294 B16896.60;29993 B16896.34;33349 B16896.3;36255 B16896.4;29993 B16896.61;36262 B16896.36;41212 B16896.7;42460 B16896.8;37228 B16896.51;41201 B16896.38;41235 B16896.11;42482 B16896.12;41201 B16896.53;45778 B16896.40;46377 B16896.87;46614 B16896.16;33349 B16896.63;41212 B16896.42;45120 B16896.19;45794 B16896.20;36255 B16896.64;42460 B16896.44;45794 B16896.23;46623 B16896.24;41235 B16896.55;46377 B16896.85;45807 B16896.27;46647 B16896.86;42482 B16896.57;46614 B16896.48;46647 B16896.88;47350 B16896.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14670 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1073709) 33554432, degreeTerms% "14670 1;14671 -1;26310 -1;30005 -1;33349 -1;36255 -1;37237 -1;41196 -1;41212 -1;42460 -1;30014 -1;36274 -1;41235 -1;42482 -1;41215 -1;45788 -1;46377 -1;46614 -1;33372 -1;41247 -2;45120 -1;45794 -2;46369 -1;46623 -1;36266 -1;42493 -2;45807 -1;46647 -2;46628 -1;47350 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14671 B16896.0;26310 B16896.89;30005 B16896.2;33349 B16896.3;36255 B16896.4;37237 B16896.5;41196 B16896.6;41212 B16896.7;42460 B16896.8;30014 B16896.90;36274 B16896.84;41235 B16896.11;42482 B16896.12;41215 B16896.13;45788 B16896.14;46377 B16896.87;46614 B16896.16;33372 B16896.17;41247 B16896.18;45120 B16896.19;45794 B16896.20;41247 B16896.21;46369 B16896.22;45794 B16896.23;46623 B16896.24;36266 B16896.25;42493 B16896.58;45807 B16896.27;46647 B16896.86;42493 B16896.67;46628 B16896.30;46647 B16896.88;47350 B16896.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14670 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (29043) 8388608, degreeTerms% "14670 1;14673 -1;26287 -1;33341 -1;29993 -1;36262 -1;37237 -1;41196 -2;41212 -1;42460 -2;33347 -1;45112 -1;41201 -1;45778 -1;41215 -1;45788 -2;46377 -1;46614 -2;30005 -1;36255 -1;41247 -1;46369 -1;45794 -1;46623 -1;36274 -1;42482 -1;42493 -1;46628 -1;46647 -1;47350 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14673 B16896.0;26287 B16896.33;29993 B16896.34;30005 B16896.2;36255 B16896.4;33341 B16896.35;36262 B16896.36;41196 B16896.6;42460 B16896.8;33347 B16896.83;41201 B16896.38;36274 B16896.84;42482 B16896.12;45112 B16896.39;45778 B16896.40;45788 B16896.14;46614 B16896.16;37237 B16896.41;41212 B16896.42;41247 B16896.18;45794 B16896.20;41196 B16896.43;42460 B16896.44;46369 B16896.22;46623 B16896.24;41215 B16896.45;46377 B16896.85;42493 B16896.58;46647 B16896.86;45788 B16896.47;46614 B16896.48;46628 B16896.30;47350 B16896.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14670 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-833523) 67108864, degreeTerms% "14670 1;14672 -1;26297 -1;33347 -2;37228 -1;41201 -2;30014 -2;36274 -2;41235 -2;42482 -2;45112 -1;45778 -1;41215 -2;45788 -2;46377 -2;46614 -2;36266 -1;42493 -2;45807 -1;46647 -2;46628 -1;47350 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14672 B16896.49;26297 B16896.50;33347 B16896.83;37228 B16896.51;41201 B16896.38;30014 B16896.90;36274 B16896.84;41235 B16896.11;42482 B16896.12;33347 B16896.91;45112 B16896.39;41201 B16896.53;45778 B16896.40;41215 B16896.13;45788 B16896.14;46377 B16896.87;46614 B16896.16;30014 B16896.69;41215 B16896.45;41235 B16896.55;46377 B16896.85;36266 B16896.25;42493 B16896.58;45807 B16896.27;46647 B16896.86;36274 B16896.92;45788 B16896.47;42482 B16896.57;46614 B16896.48;42493 B16896.67;46628 B16896.30;46647 B16896.88;47350 B16896.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14670 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1073709) 33554432, degreeTerms% "14670 1;14671 -1;26310 -1;37237 -1;33349 -1;41212 -1;33372 -1;41247 -2;45120 -1;45794 -2;30005 -1;41196 -1;36255 -1;42460 -1;46369 -1;46623 -1;30014 -1;41215 -1;41235 -1;46377 -1;36266 -1;42493 -2;45807 -1;46647 -2;36274 -1;45788 -1;42482 -1;46614 -1;46628 -1;47350 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14671 B16896.0;26310 B16896.89;30005 B16896.2;33349 B16896.3;36255 B16896.4;37237 B16896.5;41196 B16896.6;41212 B16896.7;42460 B16896.8;30014 B16896.90;36274 B16896.84;41235 B16896.11;42482 B16896.12;41215 B16896.13;45788 B16896.14;46377 B16896.87;46614 B16896.16;33372 B16896.17;41247 B16896.18;45120 B16896.19;45794 B16896.20;41247 B16896.21;46369 B16896.22;45794 B16896.23;46623 B16896.24;36266 B16896.25;42493 B16896.58;45807 B16896.27;46647 B16896.86;42493 B16896.67;46628 B16896.30;46647 B16896.88;47350 B16896.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14675 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (612507) 67108864, degreeTerms% "14675 1;14676 -1;26290 -1;29997 -1;30003 -1;36258 -2;33342 -1;36270 -1;41192 -3;42464 -3;33358 -1;41208 -1;42481 -1;45115 -1;45779 -1;45787 -3;46618 -3;37234 -1;41239 -2;46370 -1;46634 -2;46391 -1;47351 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14676 B16896.93;26290 B16896.33;29997 B16896.34;30003 B16896.2;36258 B16896.4;33342 B16896.35;36270 B16896.36;41192 B16896.6;42464 B16896.8;33358 B16896.37;41208 B16896.38;36258 B16896.84;42481 B16896.12;45115 B16896.39;45779 B16896.40;45787 B16896.14;46618 B16896.16;37234 B16896.41;41239 B16896.42;41192 B16896.18;45787 B16896.94;41192 B16896.43;42464 B16896.44;46370 B16896.22;46634 B16896.24;41239 B16896.45;46391 B16896.46;42464 B16896.26;46618 B16896.86;45787 B16896.47;46618 B16896.48;46634 B16896.30;47351 B16896.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14675 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-229253) 67108864, degreeTerms% "14675 1;14677 -1;26306 -1;29997 -2;33358 -2;36258 -2;36270 -1;41239 -2;42464 -2;37247 -1;41208 -4;42481 -2;45779 -2;46391 -2;46618 -4;45115 -1;45787 -2;46634 -1;47351 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14677 B16896.95;26306 B16896.60;29997 B16896.34;33358 B16896.96;36258 B16896.4;29997 B16896.61;36270 B16896.36;41239 B16896.7;42464 B16896.8;37247 B16896.51;41208 B16896.38;41208 B16896.11;42481 B16896.12;41208 B16896.53;45779 B16896.40;46391 B16896.97;46618 B16896.16;33358 B16896.71;41239 B16896.42;45115 B16896.98;45787 B16896.94;36258 B16896.64;42464 B16896.44;45787 B16896.73;46634 B16896.24;41208 B16896.55;46391 B16896.46;45779 B16896.27;46618 B16896.86;42481 B16896.57;46618 B16896.48;46618 B16896.88;47351 B16896.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14675 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (612507) 67108864, degreeTerms% "14675 1;14676 -1;26290 -1;30003 -1;33358 -1;36258 -2;37234 -1;41192 -3;41239 -2;42464 -3;29997 -1;41208 -1;42481 -1;45787 -3;46391 -1;46618 -3;33342 -1;45115 -1;46370 -1;46634 -2;36270 -1;45779 -1;47351 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14676 B16896.93;26290 B16896.33;29997 B16896.34;30003 B16896.2;36258 B16896.4;33342 B16896.35;36270 B16896.36;41192 B16896.6;42464 B16896.8;33358 B16896.37;41208 B16896.38;36258 B16896.84;42481 B16896.12;45115 B16896.39;45779 B16896.40;45787 B16896.14;46618 B16896.16;37234 B16896.41;41239 B16896.42;41192 B16896.18;45787 B16896.94;41192 B16896.43;42464 B16896.44;46370 B16896.22;46634 B16896.24;41239 B16896.45;46391 B16896.46;42464 B16896.26;46618 B16896.86;45787 B16896.47;46618 B16896.48;46634 B16896.30;47351 B16896.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14675 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (612507) 67108864, degreeTerms% "14675 1;14676 -1;26290 -1;33342 -1;29997 -1;36270 -1;37234 -1;41192 -3;41239 -2;42464 -3;33358 -1;45115 -1;41208 -1;45779 -1;45787 -3;46391 -1;46618 -3;30003 -1;36258 -2;46370 -1;46634 -2;42481 -1;47351 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14676 B16896.93;26290 B16896.33;29997 B16896.34;30003 B16896.2;36258 B16896.4;33342 B16896.35;36270 B16896.36;41192 B16896.6;42464 B16896.8;33358 B16896.37;41208 B16896.38;36258 B16896.84;42481 B16896.12;45115 B16896.39;45779 B16896.40;45787 B16896.14;46618 B16896.16;37234 B16896.41;41239 B16896.42;41192 B16896.18;45787 B16896.94;41192 B16896.43;42464 B16896.44;46370 B16896.22;46634 B16896.24;41239 B16896.45;46391 B16896.46;42464 B16896.26;46618 B16896.86;45787 B16896.47;46618 B16896.48;46634 B16896.30;47351 B16896.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16912
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16928

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14675 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-229253) 67108864, degreeTerms% "14675 1;14677 -1;26306 -1;33358 -2;37247 -1;41208 -4;29997 -2;36258 -2;42481 -2;45115 -1;45779 -2;41239 -2;45787 -2;46391 -2;46618 -4;36270 -1;42464 -2;46634 -1;47351 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14677 B16896.95;26306 B16896.60;29997 B16896.34;33358 B16896.96;36258 B16896.4;29997 B16896.61;36270 B16896.36;41239 B16896.7;42464 B16896.8;37247 B16896.51;41208 B16896.38;41208 B16896.11;42481 B16896.12;41208 B16896.53;45779 B16896.40;46391 B16896.97;46618 B16896.16;33358 B16896.71;41239 B16896.42;45115 B16896.98;45787 B16896.94;36258 B16896.64;42464 B16896.44;45787 B16896.73;46634 B16896.24;41208 B16896.55;46391 B16896.46;45779 B16896.27;46618 B16896.86;42481 B16896.57;46618 B16896.48;46618 B16896.88;47351 B16896.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 3), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14675 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (612507) 67108864, degreeTerms% "14675 1;14676 -1;26290 -1;37234 -1;33358 -1;41239 -2;33342 -1;41192 -3;45115 -1;45787 -3;30003 -1;36258 -2;42464 -3;46370 -1;46634 -2;29997 -1;41208 -1;46391 -1;36270 -1;45779 -1;46618 -3;42481 -1;47351 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14676 B16896.93;26290 B16896.33;29997 B16896.34;30003 B16896.2;36258 B16896.4;33342 B16896.35;36270 B16896.36;41192 B16896.6;42464 B16896.8;33358 B16896.37;41208 B16896.38;36258 B16896.84;42481 B16896.12;45115 B16896.39;45779 B16896.40;45787 B16896.14;46618 B16896.16;37234 B16896.41;41239 B16896.42;41192 B16896.18;45787 B16896.94;41192 B16896.43;42464 B16896.44;46370 B16896.22;46634 B16896.24;41239 B16896.45;46391 B16896.46;42464 B16896.26;46618 B16896.86;45787 B16896.47;46618 B16896.48;46634 B16896.30;47351 B16896.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14678 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-500111) 33554432, degreeTerms% "14678 1;14679 -1;26292 -1;30008 -2;36260 -1;33343 -2;36271 -2;41209 -2;42487 -2;45116 -1;45793 -2;46622 -1;37225 -1;41228 -4;45805 -2;42494 -2;46372 -2;46644 -4;47352 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14679 B16896.99;26292 B16896.33;30008 B16896.34;30008 B16896.2;36260 B16896.4;33343 B16896.35;36271 B16896.36;41209 B16896.6;42487 B16896.8;33343 B16896.37;41209 B16896.38;36271 B16896.10;42487 B16896.12;45116 B16896.39;45793 B16896.40;45793 B16896.14;46622 B16896.16;37225 B16896.41;41228 B16896.42;41228 B16896.18;45805 B16896.20;41228 B16896.43;42494 B16896.100;46372 B16896.22;46644 B16896.24;41228 B16896.45;46372 B16896.46;42494 B16896.26;46644 B16896.28;45805 B16896.47;46644 B16896.101;46644 B16896.70;47352 B16896.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14678 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (813813) 67108864, degreeTerms% "14678 1;14680 -1;26307 -1;30008 -1;33371 -1;36260 -1;30020 -1;36271 -2;41261 -3;42487 -3;37248 -1;41209 -2;45793 -3;46393 -1;46622 -2;33343 -1;41228 -1;45116 -1;45805 -1;42494 -1;46644 -3;46372 -1;47352 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14680 B16896.93;26307 B16896.60;30008 B16896.34;33371 B16896.3;36260 B16896.4;30020 B16896.102;36271 B16896.36;41261 B16896.7;42487 B16896.8;37248 B16896.51;41209 B16896.38;41261 B16896.11;42487 B16896.12;41261 B16896.53;45793 B16896.40;46393 B16896.82;46622 B16896.16;33343 B16896.71;41228 B16896.42;45116 B16896.72;45805 B16896.20;36271 B16896.103;42494 B16896.100;45793 B16896.73;46644 B16896.24;41209 B16896.55;46372 B16896.46;45793 B16896.74;46644 B16896.28;42487 B16896.104;46644 B16896.101;46622 B16896.31;47352 B16896.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14678 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (813813) 67108864, degreeTerms% "14678 1;14680 -1;26307 -1;30008 -1;33371 -1;36260 -1;37248 -1;41209 -2;41261 -3;42487 -3;30020 -1;36271 -2;45793 -3;46393 -1;46622 -2;33343 -1;41228 -1;45116 -1;45805 -1;46372 -1;46644 -3;42494 -1;47352 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14680 B16896.93;26307 B16896.60;30008 B16896.34;33371 B16896.3;36260 B16896.4;30020 B16896.102;36271 B16896.36;41261 B16896.7;42487 B16896.8;37248 B16896.51;41209 B16896.38;41261 B16896.11;42487 B16896.12;41261 B16896.53;45793 B16896.40;46393 B16896.82;46622 B16896.16;33343 B16896.71;41228 B16896.42;45116 B16896.72;45805 B16896.20;36271 B16896.103;42494 B16896.100;45793 B16896.73;46644 B16896.24;41209 B16896.55;46372 B16896.46;45793 B16896.74;46644 B16896.28;42487 B16896.104;46644 B16896.101;46622 B16896.31;47352 B16896.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14678 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (813813) 67108864, degreeTerms% "14678 1;14680 -1;26307 -1;33343 -1;30020 -1;36271 -2;37248 -1;41209 -2;41261 -3;42487 -3;33371 -1;45116 -1;45793 -3;46393 -1;46622 -2;30008 -1;41228 -1;42494 -1;46372 -1;46644 -3;36260 -1;45805 -1;47352 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14680 B16896.93;26307 B16896.60;30008 B16896.34;33371 B16896.3;36260 B16896.4;30020 B16896.102;36271 B16896.36;41261 B16896.7;42487 B16896.8;37248 B16896.51;41209 B16896.38;41261 B16896.11;42487 B16896.12;41261 B16896.53;45793 B16896.40;46393 B16896.82;46622 B16896.16;33343 B16896.71;41228 B16896.42;45116 B16896.72;45805 B16896.20;36271 B16896.103;42494 B16896.100;45793 B16896.73;46644 B16896.24;41209 B16896.55;46372 B16896.46;45793 B16896.74;46644 B16896.28;42487 B16896.104;46644 B16896.101;46622 B16896.31;47352 B16896.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14678 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (813813) 67108864, degreeTerms% "14678 1;14680 -1;26307 -1;33343 -1;37248 -1;41209 -2;30020 -1;36271 -2;41261 -3;42487 -3;33371 -1;45116 -1;45793 -3;46393 -1;46622 -2;30008 -1;41228 -1;46372 -1;42494 -1;46644 -3;36260 -1;45805 -1;47352 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14680 B16896.93;26307 B16896.60;30008 B16896.34;33371 B16896.3;36260 B16896.4;30020 B16896.102;36271 B16896.36;41261 B16896.7;42487 B16896.8;37248 B16896.51;41209 B16896.38;41261 B16896.11;42487 B16896.12;41261 B16896.53;45793 B16896.40;46393 B16896.82;46622 B16896.16;33343 B16896.71;41228 B16896.42;45116 B16896.72;45805 B16896.20;36271 B16896.103;42494 B16896.100;45793 B16896.73;46644 B16896.24;41209 B16896.55;46372 B16896.46;45793 B16896.74;46644 B16896.28;42487 B16896.104;46644 B16896.101;46622 B16896.31;47352 B16896.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14678 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-500111) 33554432, degreeTerms% "14678 1;14679 -1;26292 -1;37225 -1;33343 -2;41228 -4;45116 -1;45805 -2;30008 -2;36271 -2;42494 -2;41209 -2;46372 -2;45793 -2;46644 -4;36260 -1;42487 -2;46622 -1;47352 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14679 B16896.99;26292 B16896.33;30008 B16896.34;30008 B16896.2;36260 B16896.4;33343 B16896.35;36271 B16896.36;41209 B16896.6;42487 B16896.8;33343 B16896.37;41209 B16896.38;36271 B16896.10;42487 B16896.12;45116 B16896.39;45793 B16896.40;45793 B16896.14;46622 B16896.16;37225 B16896.41;41228 B16896.42;41228 B16896.18;45805 B16896.20;41228 B16896.43;42494 B16896.100;46372 B16896.22;46644 B16896.24;41228 B16896.45;46372 B16896.46;42494 B16896.26;46644 B16896.28;45805 B16896.47;46644 B16896.101;46644 B16896.70;47352 B16896.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14681 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-260883) 67108864, degreeTerms% "14681 1;14682 -1;26295 -1;30010 -1;30012 -1;36263 -2;33351 -1;41217 -1;42488 -1;33346 -1;41211 -3;36273 -1;42489 -3;45118 -1;45795 -3;45797 -1;46625 -3;37229 -1;41234 -2;46378 -1;46375 -1;46646 -2;47353 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14682 B16896.93;26295 B16896.33;30010 B16896.34;30012 B16896.2;36263 B16896.4;33351 B16896.35;36263 B16896.36;41217 B16896.6;42488 B16896.8;33346 B16896.37;41211 B16896.38;36273 B16896.10;42489 B16896.12;45118 B16896.105;45795 B16896.40;45797 B16896.14;46625 B16896.16;37229 B16896.41;41211 B16896.42;41234 B16896.18;45795 B16896.20;41234 B16896.43;42489 B16896.100;46378 B16896.22;46625 B16896.24;41211 B16896.45;46375 B16896.46;42489 B16896.58;46646 B16896.28;45795 B16896.106;46646 B16896.48;46625 B16896.70;47353 B16896.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14681 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-260883) 67108864, degreeTerms% "14681 1;14682 -1;26295 -1;30010 -1;33351 -1;36263 -2;30012 -1;41217 -1;42488 -1;37229 -1;41211 -3;41234 -2;42489 -3;45795 -3;46378 -1;46625 -3;33346 -1;45118 -1;36273 -1;45797 -1;46375 -1;46646 -2;47353 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14682 B16896.93;26295 B16896.33;30010 B16896.34;30012 B16896.2;36263 B16896.4;33351 B16896.35;36263 B16896.36;41217 B16896.6;42488 B16896.8;33346 B16896.37;41211 B16896.38;36273 B16896.10;42489 B16896.12;45118 B16896.105;45795 B16896.40;45797 B16896.14;46625 B16896.16;37229 B16896.41;41211 B16896.42;41234 B16896.18;45795 B16896.20;41234 B16896.43;42489 B16896.100;46378 B16896.22;46625 B16896.24;41211 B16896.45;46375 B16896.46;42489 B16896.58;46646 B16896.28;45795 B16896.106;46646 B16896.48;46625 B16896.70;47353 B16896.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14681 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2363353) 33554432, degreeTerms% "14681 1;14683 -1;26309 -1;30012 -2;33351 -2;36263 -2;37249 -1;41217 -4;42488 -2;36273 -1;41234 -2;42489 -2;45797 -2;46378 -2;46625 -4;45118 -1;45795 -2;46646 -1;47353 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14683 B16896.78;26309 B16896.1;30012 B16896.2;33351 B16896.3;36263 B16896.4;37249 B16896.81;41217 B16896.6;41217 B16896.7;42488 B16896.8;30012 B16896.90;36273 B16896.10;41234 B16896.11;42489 B16896.12;41217 B16896.13;45797 B16896.14;46378 B16896.82;46625 B16896.16;33351 B16896.75;41234 B16896.18;45118 B16896.107;45795 B16896.20;41217 B16896.21;46378 B16896.22;45797 B16896.23;46625 B16896.24;36263 B16896.76;42489 B16896.58;45795 B16896.74;46646 B16896.28;42488 B16896.67;46625 B16896.70;46625 B16896.88;47353 B16896.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14681 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2363353) 33554432, degreeTerms% "14681 1;14683 -1;26309 -1;33351 -2;30012 -2;36263 -2;37249 -1;41217 -4;42488 -2;45118 -1;41234 -2;45795 -2;45797 -2;46378 -2;46625 -4;36273 -1;42489 -2;46646 -1;47353 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14683 B16896.78;26309 B16896.1;30012 B16896.2;33351 B16896.3;36263 B16896.4;37249 B16896.81;41217 B16896.6;41217 B16896.7;42488 B16896.8;30012 B16896.90;36273 B16896.10;41234 B16896.11;42489 B16896.12;41217 B16896.13;45797 B16896.14;46378 B16896.82;46625 B16896.16;33351 B16896.75;41234 B16896.18;45118 B16896.107;45795 B16896.20;41217 B16896.21;46378 B16896.22;45797 B16896.23;46625 B16896.24;36263 B16896.76;42489 B16896.58;45795 B16896.74;46646 B16896.28;42488 B16896.67;46625 B16896.70;46625 B16896.88;47353 B16896.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14681 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-260883) 67108864, degreeTerms% "14681 1;14682 -1;26295 -1;33346 -1;37229 -1;41211 -3;30012 -1;36273 -1;41234 -2;42489 -3;33351 -1;45118 -1;45795 -3;41217 -1;45797 -1;46378 -1;46625 -3;30010 -1;46375 -1;36263 -2;46646 -2;42488 -1;47353 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14682 B16896.93;26295 B16896.33;30010 B16896.34;30012 B16896.2;36263 B16896.4;33351 B16896.35;36263 B16896.36;41217 B16896.6;42488 B16896.8;33346 B16896.37;41211 B16896.38;36273 B16896.10;42489 B16896.12;45118 B16896.105;45795 B16896.40;45797 B16896.14;46625 B16896.16;37229 B16896.41;41211 B16896.42;41234 B16896.18;45795 B16896.20;41234 B16896.43;42489 B16896.100;46378 B16896.22;46625 B16896.24;41211 B16896.45;46375 B16896.46;42489 B16896.58;46646 B16896.28;45795 B16896.106;46646 B16896.48;46625 B16896.70;47353 B16896.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7100, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14681 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-260883) 67108864, degreeTerms% "14681 1;14682 -1;26295 -1;37229 -1;33346 -1;41211 -3;33351 -1;41234 -2;45118 -1;45795 -3;30012 -1;36273 -1;42489 -3;41217 -1;46378 -1;45797 -1;46625 -3;30010 -1;46375 -1;36263 -2;46646 -2;42488 -1;47353 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14682 B16896.93;26295 B16896.33;30010 B16896.34;30012 B16896.2;36263 B16896.4;33351 B16896.35;36263 B16896.36;41217 B16896.6;42488 B16896.8;33346 B16896.37;41211 B16896.38;36273 B16896.10;42489 B16896.12;45118 B16896.105;45795 B16896.40;45797 B16896.14;46625 B16896.16;37229 B16896.41;41211 B16896.42;41234 B16896.18;45795 B16896.20;41234 B16896.43;42489 B16896.100;46378 B16896.22;46625 B16896.24;41211 B16896.45;46375 B16896.46;42489 B16896.58;46646 B16896.28;45795 B16896.106;46646 B16896.48;46625 B16896.70;47353 B16896.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07100.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14684 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-619555) 33554432, degreeTerms% "14684 1;14687 -1;26316 -1;30024 -1;30067 -1;36282 -2;33452 -1;41355 -1;42503 -1;33596 -1;41264 -2;36464 -1;42560 -2;45196 -1;45812 -2;45884 -1;46660 -2;37328 -1;41662 -1;41950 -1;46394 -1;42157 -1;46465 -1;43147 -1;46895 -2;46635 -1;47375 -1;47474 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14687 B16896.108;26316 B16896.109;30024 B16896.110;30067 B16896.111;36282 B16896.112;33452 B16896.113;36282 B16896.114;41355 B16896.115;42503 B16896.116;33596 B16896.117;41264 B16896.118;36464 B16896.119;42560 B16896.120;45196 B16896.121;45812 B16896.122;45884 B16896.123;46660 B16896.124;37328 B16896.125;41264 B16896.126;41662 B16896.127;45812 B16896.128;41950 B16896.129;42560 B16896.130;46394 B16896.131;46660 B16896.132;42157 B16896.133;46465 B16896.134;43147 B16896.135;46895 B16896.136;46635 B16896.137;46895 B16896.138;47375 B16896.139;47474 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14684 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-619555) 33554432, degreeTerms% "14684 1;14687 -1;26316 -1;30024 -1;33452 -1;36282 -2;30067 -1;41355 -1;42503 -1;37328 -1;41264 -2;41950 -1;42560 -2;41662 -1;45812 -2;46394 -1;46660 -2;33596 -1;45196 -1;36464 -1;45884 -1;42157 -1;46465 -1;46635 -1;46895 -2;43147 -1;47375 -1;47474 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14687 B16896.108;26316 B16896.109;30024 B16896.110;30067 B16896.111;36282 B16896.112;33452 B16896.113;36282 B16896.114;41355 B16896.115;42503 B16896.116;33596 B16896.117;41264 B16896.118;36464 B16896.119;42560 B16896.120;45196 B16896.121;45812 B16896.122;45884 B16896.123;46660 B16896.124;37328 B16896.125;41264 B16896.126;41662 B16896.127;45812 B16896.128;41950 B16896.129;42560 B16896.130;46394 B16896.131;46660 B16896.132;42157 B16896.133;46465 B16896.134;43147 B16896.135;46895 B16896.136;46635 B16896.137;46895 B16896.138;47375 B16896.139;47474 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows16928
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows16944

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14684 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-213205) 16777216, degreeTerms% "14684 1;14686 -1;27090 -1;30067 -1;33452 -1;36282 -1;38945 -1;41355 -2;42503 -1;34094 -1;36464 -1;41950 -1;42560 -1;45431 -2;45884 -2;46394 -2;46660 -2;39257 -1;41662 -1;45196 -1;45812 -1;42497 -1;43147 -1;46635 -1;46895 -1;47354 -1;47375 -2;47474 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14686 B16896.108;27090 B16896.141;30067 B16896.111;33452 B16896.142;36282 B16896.112;38945 B16896.143;41355 B16896.115;41355 B16896.144;42503 B16896.116;34094 B16896.145;36464 B16896.119;41950 B16896.146;42560 B16896.120;45431 B16896.147;45884 B16896.123;46394 B16896.148;46660 B16896.124;39257 B16896.149;41662 B16896.127;45196 B16896.150;45812 B16896.128;45431 B16896.151;46394 B16896.131;45884 B16896.152;46660 B16896.132;42497 B16896.153;43147 B16896.135;46635 B16896.154;46895 B16896.136;47354 B16896.155;47375 B16896.139;47375 B16896.156;47474 B16896.140"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14684 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-213205) 16777216, degreeTerms% "14684 1;14686 -1;27090 -1;33452 -1;30067 -1;36282 -1;38945 -1;41355 -2;42503 -1;39257 -1;45196 -1;41662 -1;45812 -1;45431 -2;45884 -2;46394 -2;46660 -2;34094 -1;41950 -1;36464 -1;42560 -1;42497 -1;46635 -1;43147 -1;46895 -1;47354 -1;47375 -2;47474 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14686 B16896.108;27090 B16896.141;30067 B16896.111;33452 B16896.142;36282 B16896.112;38945 B16896.143;41355 B16896.115;41355 B16896.144;42503 B16896.116;34094 B16896.145;36464 B16896.119;41950 B16896.146;42560 B16896.120;45431 B16896.147;45884 B16896.123;46394 B16896.148;46660 B16896.124;39257 B16896.149;41662 B16896.127;45196 B16896.150;45812 B16896.128;45431 B16896.151;46394 B16896.131;45884 B16896.152;46660 B16896.132;42497 B16896.153;43147 B16896.135;46635 B16896.154;46895 B16896.136;47354 B16896.155;47375 B16896.139;47375 B16896.156;47474 B16896.140"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14684 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-999029) 67108864, degreeTerms% "14684 1;14685 -1;30557 -1;33596 -1;37328 -1;41264 -1;34094 -1;36464 -1;41950 -1;42560 -1;39257 -1;45196 -1;41662 -1;45812 -1;45431 -1;45884 -1;46394 -1;46660 -1;37638 -1;42157 -2;46465 -1;42497 -2;43147 -2;46635 -2;46895 -2;47354 -1;47375 -2;47474 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14685 B16896.108;30557 B16896.157;33596 B16896.117;37328 B16896.158;41264 B16896.118;34094 B16896.145;36464 B16896.119;41950 B16896.146;42560 B16896.120;39257 B16896.159;45196 B16896.121;41662 B16896.160;45812 B16896.122;45431 B16896.147;45884 B16896.123;46394 B16896.148;46660 B16896.124;37638 B16896.161;42157 B16896.133;42157 B16896.162;46465 B16896.134;42497 B16896.153;43147 B16896.135;46635 B16896.154;46895 B16896.136;42497 B16896.163;46635 B16896.137;43147 B16896.164;46895 B16896.138;47354 B16896.155;47375 B16896.139;47375 B16896.156;47474 B16896.140"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14684 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-999029) 67108864, degreeTerms% "14684 1;14685 -1;30557 -1;37328 -1;33596 -1;41264 -1;39257 -1;41662 -1;45196 -1;45812 -1;34094 -1;41950 -1;36464 -1;42560 -1;45431 -1;46394 -1;45884 -1;46660 -1;37638 -1;42157 -2;46465 -1;42497 -2;43147 -2;46635 -2;46895 -2;47354 -1;47375 -2;47474 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14685 B16896.108;30557 B16896.157;33596 B16896.117;37328 B16896.158;41264 B16896.118;34094 B16896.145;36464 B16896.119;41950 B16896.146;42560 B16896.120;39257 B16896.159;45196 B16896.121;41662 B16896.160;45812 B16896.122;45431 B16896.147;45884 B16896.123;46394 B16896.148;46660 B16896.124;37638 B16896.161;42157 B16896.133;42157 B16896.162;46465 B16896.134;42497 B16896.153;43147 B16896.135;46635 B16896.154;46895 B16896.136;42497 B16896.163;46635 B16896.137;43147 B16896.164;46895 B16896.138;47354 B16896.155;47375 B16896.139;47375 B16896.156;47474 B16896.140"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14688 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1465343) 67108864, degreeTerms% "14688 1;14694 -1;26317 -1;30025 -1;30069 -1;36283 -1;33441 -1;36286 -1;41356 -1;42504 -1;33598 -1;41266 -1;36466 -1;42563 -1;45173 -1;45813 -1;45886 -1;46662 -1;37329 -1;41270 -1;41663 -1;45816 -1;41927 -1;42565 -1;46395 -1;46665 -1;42158 -1;46468 -1;43149 -1;46898 -1;46604 -1;46899 -1;47377 -1;47475 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14694 B16896.165;26317 B16896.109;30025 B16896.110;30069 B16896.111;36283 B16896.112;33441 B16896.113;36286 B16896.114;41356 B16896.115;42504 B16896.116;33598 B16896.117;41266 B16896.118;36466 B16896.119;42563 B16896.120;45173 B16896.121;45813 B16896.122;45886 B16896.123;46662 B16896.124;37329 B16896.125;41270 B16896.126;41663 B16896.127;45816 B16896.128;41927 B16896.129;42565 B16896.130;46395 B16896.131;46665 B16896.132;42158 B16896.133;46468 B16896.134;43149 B16896.135;46898 B16896.136;46604 B16896.137;46899 B16896.138;47377 B16896.139;47475 B16896.140"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14688 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-1225915) 67108864, degreeTerms% "14688 1;14693 -1;26321 -1;30025 -1;33459 -1;36283 -1;30072 -1;36286 -1;41360 -1;42504 -1;37335 -1;41266 -1;41955 -1;42563 -1;41666 -1;45813 -1;46399 -1;46662 -1;33603 -1;41270 -1;45204 -1;45816 -1;36467 -1;42565 -1;45888 -1;46665 -1;42166 -1;46468 -1;46637 -1;46898 -1;43151 -1;46899 -1;47383 -1;47475 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14693 B16896.165;26321 B16896.166;30025 B16896.110;33459 B16896.142;36283 B16896.112;30072 B16896.167;36286 B16896.114;41360 B16896.144;42504 B16896.116;37335 B16896.158;41266 B16896.118;41955 B16896.146;42563 B16896.120;41666 B16896.160;45813 B16896.122;46399 B16896.148;46662 B16896.124;33603 B16896.168;41270 B16896.126;45204 B16896.150;45816 B16896.128;36467 B16896.169;42565 B16896.130;45888 B16896.152;46665 B16896.132;42166 B16896.162;46468 B16896.134;46637 B16896.154;46898 B16896.136;43151 B16896.164;46899 B16896.138;47383 B16896.156;47475 B16896.140"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14688 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-185069) 8388608, degreeTerms% "14688 1;14692 -1;27092 -1;30069 -1;33459 -1;36283 -1;38924 -1;41356 -1;41360 -1;42504 -1;34096 -1;36466 -1;41955 -1;42563 -1;45433 -1;45886 -1;46399 -1;46662 -1;39258 -1;41663 -1;45204 -1;45816 -1;45411 -1;46395 -1;45888 -1;46665 -1;42498 -1;43149 -1;46637 -1;46898 -1;47356 -1;47377 -1;47383 -1;47475 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14692 B16896.165;27092 B16896.141;30069 B16896.111;33459 B16896.142;36283 B16896.112;38924 B16896.170;41356 B16896.115;41360 B16896.144;42504 B16896.116;34096 B16896.145;36466 B16896.119;41955 B16896.146;42563 B16896.120;45433 B16896.147;45886 B16896.123;46399 B16896.148;46662 B16896.124;39258 B16896.149;41663 B16896.127;45204 B16896.150;45816 B16896.128;45411 B16896.151;46395 B16896.131;45888 B16896.152;46665 B16896.132;42498 B16896.153;43149 B16896.135;46637 B16896.154;46898 B16896.136;47356 B16896.155;47377 B16896.139;47383 B16896.156;47475 B16896.140"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14688 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1409149) 67108864, degreeTerms% "14688 1;14691 -1;27056 -1;33441 -1;30072 -1;36286 -1;38924 -1;41356 -1;41360 -1;42504 -1;39208 -1;45173 -1;41666 -1;45813 -1;45433 -1;45886 -1;46399 -1;46662 -1;34034 -1;41927 -1;36467 -1;42565 -1;45411 -1;46395 -1;45888 -1;46665 -1;42474 -1;46604 -1;43151 -1;46899 -1;47356 -1;47377 -1;47383 -1;47475 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14691 B16896.165;27056 B16896.171;33441 B16896.113;30072 B16896.167;36286 B16896.114;38924 B16896.170;41356 B16896.115;41360 B16896.144;42504 B16896.116;39208 B16896.159;45173 B16896.121;41666 B16896.160;45813 B16896.122;45433 B16896.147;45886 B16896.123;46399 B16896.148;46662 B16896.124;34034 B16896.172;41927 B16896.129;36467 B16896.169;42565 B16896.130;45411 B16896.151;46395 B16896.131;45888 B16896.152;46665 B16896.132;42474 B16896.163;46604 B16896.137;43151 B16896.164;46899 B16896.138;47356 B16896.155;47377 B16896.139;47383 B16896.156;47475 B16896.140"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14688 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1001009) 67108864, degreeTerms% "14688 1;14690 -1;30559 -1;33598 -1;37335 -1;41266 -1;34096 -1;36466 -1;41955 -1;42563 -1;39208 -1;45173 -1;41666 -1;45813 -1;45433 -1;45886 -1;46399 -1;46662 -1;37639 -1;42158 -1;42166 -1;46468 -1;42498 -1;43149 -1;46637 -1;46898 -1;42474 -1;46604 -1;43151 -1;46899 -1;47356 -1;47377 -1;47383 -1;47475 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14690 B16896.165;30559 B16896.157;33598 B16896.117;37335 B16896.158;41266 B16896.118;34096 B16896.145;36466 B16896.119;41955 B16896.146;42563 B16896.120;39208 B16896.159;45173 B16896.121;41666 B16896.160;45813 B16896.122;45433 B16896.147;45886 B16896.123;46399 B16896.148;46662 B16896.124;37639 B16896.161;42158 B16896.133;42166 B16896.162;46468 B16896.134;42498 B16896.153;43149 B16896.135;46637 B16896.154;46898 B16896.136;42474 B16896.163;46604 B16896.137;43151 B16896.164;46899 B16896.138;47356 B16896.155;47377 B16896.139;47383 B16896.156;47475 B16896.140"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14688 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-291913) 16777216, degreeTerms% "14688 1;14689 -1;30560 -1;37329 -1;33603 -1;41270 -1;39258 -1;41663 -1;45204 -1;45816 -1;34034 -1;41927 -1;36467 -1;42565 -1;45411 -1;46395 -1;45888 -1;46665 -1;37639 -1;42158 -1;42166 -1;46468 -1;42498 -1;43149 -1;46637 -1;46898 -1;42474 -1;46604 -1;43151 -1;46899 -1;47356 -1;47377 -1;47383 -1;47475 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14689 B16896.165;30560 B16896.173;37329 B16896.125;33603 B16896.168;41270 B16896.126;39258 B16896.149;41663 B16896.127;45204 B16896.150;45816 B16896.128;34034 B16896.172;41927 B16896.129;36467 B16896.169;42565 B16896.130;45411 B16896.151;46395 B16896.131;45888 B16896.152;46665 B16896.132;37639 B16896.161;42158 B16896.133;42166 B16896.162;46468 B16896.134;42498 B16896.153;43149 B16896.135;46637 B16896.154;46898 B16896.136;42474 B16896.163;46604 B16896.137;43151 B16896.164;46899 B16896.138;47356 B16896.155;47377 B16896.139;47383 B16896.156;47475 B16896.140"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14695 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-279613) 67108864, degreeTerms% "14695 1;14701 -1;26318 -1;30026 -1;30068 -1;36284 -1;33454 -1;36288 -1;41357 -1;42506 -1;33585 -1;41265 -1;36455 -1;42561 -1;45185 -1;45814 -1;45885 -1;46663 -1;37330 -1;41271 -1;41651 -1;45818 -1;41953 -1;42571 -1;46398 -1;46668 -1;42134 -1;46452 -1;43130 -1;46885 -1;46642 -1;46907 -1;47376 -1;47476 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14701 B16896.165;26318 B16896.109;30026 B16896.110;30068 B16896.111;36284 B16896.112;33454 B16896.113;36288 B16896.114;41357 B16896.115;42506 B16896.116;33585 B16896.117;41265 B16896.118;36455 B16896.119;42561 B16896.120;45185 B16896.121;45814 B16896.122;45885 B16896.123;46663 B16896.124;37330 B16896.125;41271 B16896.126;41651 B16896.127;45818 B16896.128;41953 B16896.129;42571 B16896.130;46398 B16896.131;46668 B16896.132;42134 B16896.133;46452 B16896.134;43130 B16896.135;46885 B16896.136;46642 B16896.137;46907 B16896.138;47376 B16896.139;47476 B16896.140"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14695 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (509157) 67108864, degreeTerms% "14695 1;14700 -1;26323 -1;30026 -1;33460 -1;36284 -1;30077 -1;36288 -1;41365 -1;42506 -1;37332 -1;41265 -1;41954 -1;42561 -1;41669 -1;45814 -1;46400 -1;46663 -1;33606 -1;41271 -1;45205 -1;45818 -1;36472 -1;42571 -1;45892 -1;46668 -1;42164 -1;46452 -1;46630 -1;46885 -1;43157 -1;46907 -1;47387 -1;47476 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14700 B16896.165;26323 B16896.166;30026 B16896.110;33460 B16896.142;36284 B16896.112;30077 B16896.167;36288 B16896.114;41365 B16896.144;42506 B16896.116;37332 B16896.158;41265 B16896.118;41954 B16896.146;42561 B16896.120;41669 B16896.160;45814 B16896.122;46400 B16896.148;46663 B16896.124;33606 B16896.168;41271 B16896.126;45205 B16896.150;45818 B16896.128;36472 B16896.169;42571 B16896.130;45892 B16896.152;46668 B16896.132;42164 B16896.162;46452 B16896.134;46630 B16896.154;46885 B16896.136;43157 B16896.164;46907 B16896.138;47387 B16896.156;47476 B16896.140"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14695 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-155183) 33554432, degreeTerms% "14695 1;14699 -1;27091 -1;30068 -1;33460 -1;36284 -1;38946 -1;41357 -1;41365 -1;42506 -1;34072 -1;36455 -1;41954 -1;42561 -1;45432 -1;45885 -1;46400 -1;46663 -1;39253 -1;41651 -1;45205 -1;45818 -1;45436 -1;46398 -1;45892 -1;46668 -1;42465 -1;43130 -1;46630 -1;46885 -1;47355 -1;47376 -1;47387 -1;47476 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14699 B16896.165;27091 B16896.141;30068 B16896.111;33460 B16896.142;36284 B16896.112;38946 B16896.143;41357 B16896.115;41365 B16896.144;42506 B16896.116;34072 B16896.145;36455 B16896.119;41954 B16896.146;42561 B16896.120;45432 B16896.147;45885 B16896.123;46400 B16896.148;46663 B16896.124;39253 B16896.149;41651 B16896.127;45205 B16896.150;45818 B16896.128;45436 B16896.151;46398 B16896.131;45892 B16896.152;46668 B16896.132;42465 B16896.174;43130 B16896.135;46630 B16896.154;46885 B16896.136;47355 B16896.175;47376 B16896.139;47387 B16896.156;47476 B16896.140"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14695 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (460117) 67108864, degreeTerms% "14695 1;14698 -1;27095 -1;33454 -1;30077 -1;36288 -1;38946 -1;41357 -1;41365 -1;42506 -1;39242 -1;45185 -1;41669 -1;45814 -1;45432 -1;45885 -1;46400 -1;46663 -1;34097 -1;41953 -1;36472 -1;42571 -1;45436 -1;46398 -1;45892 -1;46668 -1;42499 -1;46642 -1;43157 -1;46907 -1;47355 -1;47376 -1;47387 -1;47476 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14698 B16896.165;27095 B16896.171;33454 B16896.113;30077 B16896.167;36288 B16896.114;38946 B16896.143;41357 B16896.115;41365 B16896.144;42506 B16896.116;39242 B16896.159;45185 B16896.121;41669 B16896.160;45814 B16896.122;45432 B16896.147;45885 B16896.123;46400 B16896.148;46663 B16896.124;34097 B16896.172;41953 B16896.129;36472 B16896.169;42571 B16896.130;45436 B16896.151;46398 B16896.131;45892 B16896.152;46668 B16896.132;42499 B16896.163;46642 B16896.137;43157 B16896.164;46907 B16896.138;47355 B16896.175;47376 B16896.139;47387 B16896.156;47476 B16896.140"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14695 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-101317) 67108864, degreeTerms% "14695 1;14697 -1;30523 -1;33585 -1;37332 -1;41265 -1;34072 -1;36455 -1;41954 -1;42561 -1;39242 -1;45185 -1;41669 -1;45814 -1;45432 -1;45885 -1;46400 -1;46663 -1;37610 -1;42134 -1;42164 -1;46452 -1;42465 -1;43130 -1;46630 -1;46885 -1;42499 -1;46642 -1;43157 -1;46907 -1;47355 -1;47376 -1;47387 -1;47476 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14697 B16896.165;30523 B16896.157;33585 B16896.117;37332 B16896.158;41265 B16896.118;34072 B16896.145;36455 B16896.119;41954 B16896.146;42561 B16896.120;39242 B16896.159;45185 B16896.121;41669 B16896.160;45814 B16896.122;45432 B16896.147;45885 B16896.123;46400 B16896.148;46663 B16896.124;37610 B16896.161;42134 B16896.133;42164 B16896.162;46452 B16896.134;42465 B16896.174;43130 B16896.135;46630 B16896.154;46885 B16896.136;42499 B16896.163;46642 B16896.137;43157 B16896.164;46907 B16896.138;47355 B16896.175;47376 B16896.139;47387 B16896.156;47476 B16896.140"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨7101, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v14695 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (4869) 33554432, degreeTerms% "14695 1;14696 -1;30563 -1;37330 -1;33606 -1;41271 -1;39253 -1;41651 -1;45205 -1;45818 -1;34097 -1;41953 -1;36472 -1;42571 -1;45436 -1;46398 -1;45892 -1;46668 -1;37610 -1;42134 -1;42164 -1;46452 -1;42465 -1;43130 -1;46630 -1;46885 -1;42499 -1;46642 -1;43157 -1;46907 -1;47355 -1;47376 -1;47387 -1;47476 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "14696 B16896.165;30563 B16896.173;37330 B16896.125;33606 B16896.168;41271 B16896.126;39253 B16896.149;41651 B16896.127;45205 B16896.150;45818 B16896.128;34097 B16896.172;41953 B16896.129;36472 B16896.169;42571 B16896.130;45436 B16896.151;46398 B16896.131;45892 B16896.152;46668 B16896.132;37610 B16896.161;42134 B16896.133;42164 B16896.162;46452 B16896.134;42465 B16896.174;43130 B16896.135;46630 B16896.154;46885 B16896.136;42499 B16896.163;46642 B16896.137;43157 B16896.164;46907 B16896.138;47355 B16896.175;47376 B16896.139;47387 B16896.156;47476 B16896.140"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07101.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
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

end EN.Certificate.ReplayDegreeRows.Rows16944
end
