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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12288
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916
public import ENReplay.Keys.P019
public import ENReplay.Keys.P033
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P037
public import ENReplay.Keys.P044
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P049
public import ENReplay.Keys.P050
public import ENReplay.Keys.P052
public import ENReplay.Keys.P053
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P056
public import ENReplay.Keys.P058
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P065
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import ENReplay.Keys.P068
public import ENReplay.Keys.P069
public import ENReplay.Keys.P043
public import ENReplay.Keys.P059

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows12352

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10259 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (253311) 67108864, degreeTerms% "10259 1;10260 -1;26458 -1;28411 -2;31728 -1;27371 -1;29339 -2;31895 -1;37081 -2;37362 -2;38862 -2;39083 -2;37381 -2;37596 -2;39105 -2;39884 -2;41921 -1;41962 -2;42022 -1;41974 -1;42028 -2;42055 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10260 B12288.106;26458 B12288.131;28411 B12288.90;28411 B12288.132;31728 B12288.91;27371 B12288.115;29339 B12288.92;29339 B12288.116;31895 B12288.93;37081 B12288.127;37362 B12288.94;38862 B12288.128;39083 B12288.95;37381 B12288.117;37596 B12288.96;39105 B12288.118;39884 B12288.97;37081 B12288.133;38862 B12288.98;37362 B12288.134;39083 B12288.99;37381 B12288.119;39105 B12288.100;37596 B12288.120;39884 B12288.101;41921 B12288.129;41962 B12288.102;41962 B12288.130;42022 B12288.103;41974 B12288.121;42028 B12288.104;42028 B12288.122;42055 B12288.105"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10264 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-376659) 33554432, degreeTerms% "10264 1;10270 -1;18693 -1;20452 -1;20460 -1;21273 -1;27357 -1;29307 -1;29317 -1;31872 -1;28384 -1;29313 -1;31713 -1;31874 -1;37353 -1;37591 -1;39072 -1;39877 -1;28409 -1;31725 -1;29338 -1;31892 -1;37363 -1;39084 -1;37597 -1;39885 -1;38855 -1;39074 -1;39099 -1;39879 -1;41963 -1;42023 -1;42029 -1;42056 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10270 B12288.106;18693 B12288.74;20452 B12288.75;20460 B12288.76;21273 B12288.77;27357 B12288.78;29307 B12288.79;29317 B12288.80;31872 B12288.81;28384 B12288.82;29313 B12288.83;31713 B12288.141;31874 B12288.142;37353 B12288.86;37591 B12288.87;39072 B12288.88;39877 B12288.89;28409 B12288.90;31725 B12288.143;29338 B12288.92;31892 B12288.144;37363 B12288.94;39084 B12288.95;37597 B12288.96;39885 B12288.97;38855 B12288.98;39074 B12288.99;39099 B12288.100;39879 B12288.101;41963 B12288.102;42023 B12288.103;42029 B12288.104;42056 B12288.105"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10264 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1470089) 67108864, degreeTerms% "10264 1;10269 -1;18694 -1;20452 -1;20453 -1;21273 -1;28407 -1;29307 -1;31712 -1;31872 -1;27358 -1;29313 -1;29308 -1;31874 -1;37360 -1;37591 -1;39080 -1;39877 -1;28387 -1;31725 -1;29330 -1;31892 -1;38863 -1;39084 -1;39104 -1;39885 -1;37354 -1;39074 -1;37592 -1;39879 -1;41964 -1;42023 -1;42024 -1;42056 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10269 B12288.106;18694 B12288.145;20452 B12288.75;20453 B12288.108;21273 B12288.77;28407 B12288.124;29307 B12288.79;31712 B12288.110;31872 B12288.81;27358 B12288.146;29313 B12288.83;29308 B12288.112;31874 B12288.142;37360 B12288.126;37591 B12288.87;39080 B12288.114;39877 B12288.89;28387 B12288.132;31725 B12288.143;29330 B12288.116;31892 B12288.144;38863 B12288.128;39084 B12288.95;39104 B12288.118;39885 B12288.97;37354 B12288.134;39074 B12288.99;37592 B12288.120;39879 B12288.101;41964 B12288.147;42023 B12288.103;42024 B12288.122;42056 B12288.105"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10264 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2063519) 67108864, degreeTerms% "10264 1;10268 -1;18706 -1;20460 -1;20453 -1;21273 -1;28426 -1;29317 -1;31712 -1;31872 -1;28420 -1;31713 -1;29308 -1;31874 -1;38853 -1;39072 -1;39080 -1;39877 -1;27368 -1;29338 -1;29330 -1;31892 -1;37380 -1;37597 -1;39104 -1;39885 -1;37376 -1;39099 -1;37592 -1;39879 -1;41972 -1;42029 -1;42024 -1;42056 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10268 B12288.106;18706 B12288.148;20460 B12288.76;20453 B12288.108;21273 B12288.77;28426 B12288.109;29317 B12288.80;31712 B12288.110;31872 B12288.81;28420 B12288.111;31713 B12288.141;29308 B12288.112;31874 B12288.142;38853 B12288.113;39072 B12288.88;39080 B12288.114;39877 B12288.89;27368 B12288.149;29338 B12288.92;29330 B12288.116;31892 B12288.144;37380 B12288.117;37597 B12288.96;39104 B12288.118;39885 B12288.97;37376 B12288.119;39099 B12288.100;37592 B12288.120;39879 B12288.101;41972 B12288.150;42029 B12288.104;42024 B12288.122;42056 B12288.105"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10264 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-269963) 16777216, degreeTerms% "10264 1;10267 -1;26453 -1;27357 -1;28407 -1;29307 -1;28426 -1;29317 -1;31712 -1;31872 -1;37066 -1;37353 -1;37360 -1;37591 -1;38853 -1;39072 -1;39080 -1;39877 -1;37083 -1;37363 -1;38863 -1;39084 -1;37380 -1;37597 -1;39104 -1;39885 -1;41922 -1;41963 -1;41964 -1;42023 -1;41972 -1;42029 -1;42024 -1;42056 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10267 B12288.106;26453 B12288.123;27357 B12288.78;28407 B12288.124;29307 B12288.79;28426 B12288.109;29317 B12288.80;31712 B12288.110;31872 B12288.81;37066 B12288.125;37353 B12288.86;37360 B12288.126;37591 B12288.87;38853 B12288.113;39072 B12288.88;39080 B12288.114;39877 B12288.89;37083 B12288.127;37363 B12288.94;38863 B12288.128;39084 B12288.95;37380 B12288.117;37597 B12288.96;39104 B12288.118;39885 B12288.97;41922 B12288.129;41963 B12288.102;41964 B12288.147;42023 B12288.103;41972 B12288.150;42029 B12288.104;42024 B12288.122;42056 B12288.105"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10264 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2799827) 67108864, degreeTerms% "10264 1;10266 -1;26434 -1;28384 -1;27358 -1;29313 -1;28420 -1;31713 -1;29308 -1;31874 -1;37066 -1;37353 -1;37360 -1;37591 -1;38853 -1;39072 -1;39080 -1;39877 -1;37067 -1;38855 -1;37354 -1;39074 -1;37376 -1;39099 -1;37592 -1;39879 -1;41922 -1;41963 -1;41964 -1;42023 -1;41972 -1;42029 -1;42024 -1;42056 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10266 B12288.106;26434 B12288.138;28384 B12288.82;27358 B12288.146;29313 B12288.83;28420 B12288.111;31713 B12288.141;29308 B12288.112;31874 B12288.142;37066 B12288.125;37353 B12288.86;37360 B12288.126;37591 B12288.87;38853 B12288.113;39072 B12288.88;39080 B12288.114;39877 B12288.89;37067 B12288.133;38855 B12288.98;37354 B12288.134;39074 B12288.99;37376 B12288.119;39099 B12288.100;37592 B12288.120;39879 B12288.101;41922 B12288.129;41963 B12288.102;41964 B12288.147;42023 B12288.103;41972 B12288.150;42029 B12288.104;42024 B12288.122;42056 B12288.105"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10264 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-343099) 67108864, degreeTerms% "10264 1;10265 -1;26437 -1;28409 -1;28387 -1;31725 -1;27368 -1;29338 -1;29330 -1;31892 -1;37083 -1;37363 -1;38863 -1;39084 -1;37380 -1;37597 -1;39104 -1;39885 -1;37067 -1;38855 -1;37354 -1;39074 -1;37376 -1;39099 -1;37592 -1;39879 -1;41922 -1;41963 -1;41964 -1;42023 -1;41972 -1;42029 -1;42024 -1;42056 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10265 B12288.106;26437 B12288.151;28409 B12288.90;28387 B12288.132;31725 B12288.143;27368 B12288.149;29338 B12288.92;29330 B12288.116;31892 B12288.144;37083 B12288.127;37363 B12288.94;38863 B12288.128;39084 B12288.95;37380 B12288.117;37597 B12288.96;39104 B12288.118;39885 B12288.97;37067 B12288.133;38855 B12288.98;37354 B12288.134;39074 B12288.99;37376 B12288.119;39099 B12288.100;37592 B12288.120;39879 B12288.101;41922 B12288.129;41963 B12288.102;41964 B12288.147;42023 B12288.103;41972 B12288.150;42029 B12288.104;42024 B12288.122;42056 B12288.105"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10271 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (48247) 33554432, degreeTerms% "10271 1;10274 -1;18695 -1;20454 -1;20457 -1;21274 -1;27359 -1;29309 -1;29315 -2;31875 -2;28385 -1;29329 -1;31723 -1;31891 -1;37355 -1;37593 -1;39075 -2;39880 -2;28408 -1;31714 -1;37361 -1;39081 -1;37595 -1;39882 -1;38856 -1;39098 -1;41965 -1;42025 -1;42027 -1;42057 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10274 B12288.152;18695 B12288.74;20454 B12288.75;20457 B12288.76;21274 B12288.77;27359 B12288.78;29309 B12288.79;29315 B12288.80;31875 B12288.81;28385 B12288.82;29329 B12288.83;31723 B12288.84;31891 B12288.85;37355 B12288.86;37593 B12288.87;39075 B12288.88;39880 B12288.89;28408 B12288.90;31714 B12288.143;29315 B12288.92;31875 B12288.144;37361 B12288.94;39081 B12288.95;37595 B12288.96;39882 B12288.97;38856 B12288.153;39098 B12288.99;39075 B12288.100;39880 B12288.154;41965 B12288.102;42025 B12288.103;42027 B12288.104;42057 B12288.105"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10271 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-45237) 2097152, degreeTerms% "10271 1;10275 -1;18705 -1;20454 -2;21274 -1;28422 -2;29309 -2;31714 -2;31875 -2;27367 -1;29329 -2;31891 -1;37375 -2;37593 -2;39098 -2;39880 -2;38860 -1;39081 -2;39882 -1;41971 -1;42025 -2;42057 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10275 B12288.152;18705 B12288.136;20454 B12288.75;20454 B12288.155;21274 B12288.77;28422 B12288.124;29309 B12288.79;31714 B12288.110;31875 B12288.81;27367 B12288.137;29329 B12288.83;29329 B12288.112;31891 B12288.85;37375 B12288.126;37593 B12288.87;39098 B12288.114;39880 B12288.89;28422 B12288.132;31714 B12288.143;29309 B12288.116;31875 B12288.144;38860 B12288.128;39081 B12288.95;39081 B12288.118;39882 B12288.97;37375 B12288.134;39098 B12288.99;37593 B12288.156;39880 B12288.154;41971 B12288.130;42025 B12288.103;42025 B12288.157;42057 B12288.105"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10271 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (48247) 33554432, degreeTerms% "10271 1;10274 -1;18695 -1;20457 -1;20454 -1;21274 -1;28408 -1;29315 -2;31714 -1;31875 -2;28385 -1;31723 -1;29329 -1;31891 -1;38856 -1;39075 -2;39098 -1;39880 -2;27359 -1;29309 -1;37361 -1;37595 -1;39081 -1;39882 -1;37355 -1;37593 -1;41965 -1;42027 -1;42025 -1;42057 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10274 B12288.152;18695 B12288.74;20454 B12288.75;20457 B12288.76;21274 B12288.77;27359 B12288.78;29309 B12288.79;29315 B12288.80;31875 B12288.81;28385 B12288.82;29329 B12288.83;31723 B12288.84;31891 B12288.85;37355 B12288.86;37593 B12288.87;39075 B12288.88;39880 B12288.89;28408 B12288.90;31714 B12288.143;29315 B12288.92;31875 B12288.144;37361 B12288.94;39081 B12288.95;37595 B12288.96;39882 B12288.97;38856 B12288.153;39098 B12288.99;39075 B12288.100;39880 B12288.154;41965 B12288.102;42025 B12288.103;42027 B12288.104;42057 B12288.105"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10271 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-290693) 33554432, degreeTerms% "10271 1;10272 -1;26454 -1;27359 -1;28422 -1;29309 -1;28408 -1;29315 -1;31714 -1;31875 -1;37069 -1;37355 -1;37375 -1;37593 -1;38856 -1;39075 -1;39098 -1;39880 -1;37080 -1;37361 -2;38860 -1;39081 -2;37595 -1;39882 -1;41923 -1;41965 -2;41971 -1;42025 -2;42027 -1;42057 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10272 B12288.152;26454 B12288.123;27359 B12288.78;28422 B12288.124;29309 B12288.79;28408 B12288.109;29315 B12288.80;31714 B12288.110;31875 B12288.81;37069 B12288.125;37355 B12288.86;37375 B12288.126;37593 B12288.87;38856 B12288.113;39075 B12288.88;39098 B12288.114;39880 B12288.89;37080 B12288.127;37361 B12288.94;38860 B12288.128;39081 B12288.95;37361 B12288.117;37595 B12288.96;39081 B12288.118;39882 B12288.97;41923 B12288.129;41965 B12288.102;41971 B12288.130;42025 B12288.103;41965 B12288.150;42027 B12288.104;42025 B12288.157;42057 B12288.105"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10271 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2816423) 67108864, degreeTerms% "10271 1;10273 -1;26429 -1;28385 -2;27367 -1;29329 -2;31723 -1;31891 -1;37069 -2;37355 -2;37375 -2;37593 -2;38856 -2;39075 -2;39098 -2;39880 -2;41923 -1;41965 -2;41971 -1;42025 -2;42027 -1;42057 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10273 B12288.152;26429 B12288.138;28385 B12288.82;27367 B12288.137;29329 B12288.83;28385 B12288.111;31723 B12288.84;29329 B12288.112;31891 B12288.85;37069 B12288.125;37355 B12288.86;37375 B12288.126;37593 B12288.87;38856 B12288.113;39075 B12288.88;39098 B12288.114;39880 B12288.89;37069 B12288.158;38856 B12288.153;37375 B12288.134;39098 B12288.99;37355 B12288.119;39075 B12288.100;37593 B12288.156;39880 B12288.154;41923 B12288.129;41965 B12288.102;41971 B12288.130;42025 B12288.103;41965 B12288.150;42027 B12288.104;42025 B12288.157;42057 B12288.105"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1915, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10271 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-290693) 33554432, degreeTerms% "10271 1;10272 -1;26454 -1;28408 -1;28422 -1;31714 -1;27359 -1;29315 -1;29309 -1;31875 -1;37080 -1;37361 -2;38860 -1;39081 -2;37595 -1;39882 -1;37069 -1;38856 -1;37375 -1;39098 -1;37355 -1;39075 -1;37593 -1;39880 -1;41923 -1;41965 -2;41971 -1;42025 -2;42027 -1;42057 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10272 B12288.152;26454 B12288.123;27359 B12288.78;28422 B12288.124;29309 B12288.79;28408 B12288.109;29315 B12288.80;31714 B12288.110;31875 B12288.81;37069 B12288.125;37355 B12288.86;37375 B12288.126;37593 B12288.87;38856 B12288.113;39075 B12288.88;39098 B12288.114;39880 B12288.89;37080 B12288.127;37361 B12288.94;38860 B12288.128;39081 B12288.95;37361 B12288.117;37595 B12288.96;39081 B12288.118;39882 B12288.97;41923 B12288.129;41965 B12288.102;41971 B12288.130;42025 B12288.103;41965 B12288.150;42027 B12288.104;42025 B12288.157;42057 B12288.105"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01915.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10276 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-5242629) 67108864, degreeTerms% "10276 1;10280 -1;18709 -1;20463 -2;21275 -1;27302 -1;29347 -2;31898 -1;28543 -2;30008 -2;32863 -2;34049 -2;37250 -2;37614 -2;39448 -2;40017 -2;40971 -1;41209 -2;41932 -1;42064 -1;42187 -2;42313 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10280 B12288.159;18709 B12288.160;20463 B12288.161;20463 B12288.162;21275 B12288.163;27302 B12288.164;29347 B12288.165;29347 B12288.166;31898 B12288.167;28543 B12288.168;30008 B12288.169;32863 B12288.170;34049 B12288.171;37250 B12288.172;37614 B12288.173;39448 B12288.174;40017 B12288.175;28543 B12288.176;32863 B12288.177;30008 B12288.178;34049 B12288.179;37250 B12288.180;39448 B12288.181;37614 B12288.182;40017 B12288.183;40971 B12288.184;41209 B12288.185;41209 B12288.186;41932 B12288.187;42064 B12288.188;42187 B12288.189;42187 B12288.190;42313 B12288.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10276 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (7001) 4194304, degreeTerms% "10276 1;10279 -1;19128 -1;20463 -1;21127 -1;21275 -1;27847 -1;29347 -1;31731 -1;31898 -1;27956 -1;30008 -1;33419 -2;34049 -2;35708 -1;37614 -1;39892 -2;40017 -2;32597 -1;32863 -1;39123 -1;39448 -1;41125 -1;41209 -1;41907 -1;41932 -1;42107 -1;42187 -1;42253 -1;42313 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10279 B12288.159;19128 B12288.192;20463 B12288.161;21127 B12288.193;21275 B12288.163;27847 B12288.194;29347 B12288.165;31731 B12288.195;31898 B12288.167;27956 B12288.196;30008 B12288.169;33419 B12288.197;34049 B12288.171;35708 B12288.198;37614 B12288.173;39892 B12288.199;40017 B12288.175;32597 B12288.200;32863 B12288.177;33419 B12288.201;34049 B12288.179;39123 B12288.202;39448 B12288.181;39892 B12288.203;40017 B12288.183;41125 B12288.204;41209 B12288.185;41907 B12288.205;41932 B12288.187;42107 B12288.206;42187 B12288.189;42253 B12288.207;42313 B12288.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10276 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (7001) 4194304, degreeTerms% "10276 1;10279 -1;19128 -1;20463 -1;21127 -1;21275 -1;27847 -1;29347 -1;31731 -1;31898 -1;32597 -1;32863 -1;33419 -2;34049 -2;39123 -1;39448 -1;39892 -2;40017 -2;27956 -1;30008 -1;35708 -1;37614 -1;41125 -1;41209 -1;41907 -1;41932 -1;42107 -1;42187 -1;42253 -1;42313 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10279 B12288.159;19128 B12288.192;20463 B12288.161;21127 B12288.193;21275 B12288.163;27847 B12288.194;29347 B12288.165;31731 B12288.195;31898 B12288.167;27956 B12288.196;30008 B12288.169;33419 B12288.197;34049 B12288.171;35708 B12288.198;37614 B12288.173;39892 B12288.199;40017 B12288.175;32597 B12288.200;32863 B12288.177;33419 B12288.201;34049 B12288.179;39123 B12288.202;39448 B12288.181;39892 B12288.203;40017 B12288.183;41125 B12288.204;41209 B12288.185;41907 B12288.205;41932 B12288.187;42107 B12288.206;42187 B12288.189;42253 B12288.207;42313 B12288.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12352
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12368

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10276 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-3388783) 67108864, degreeTerms% "10276 1;10278 -1;25641 -1;27302 -1;27847 -2;29347 -2;31731 -1;31898 -1;29709 -2;37250 -2;35708 -2;37614 -2;39123 -2;39448 -2;39892 -2;40017 -2;36148 -1;42064 -1;42107 -2;42187 -2;42253 -1;42313 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10278 B12288.159;25641 B12288.208;27302 B12288.164;27847 B12288.194;29347 B12288.165;27847 B12288.209;29347 B12288.166;31731 B12288.195;31898 B12288.167;29709 B12288.210;37250 B12288.172;35708 B12288.198;37614 B12288.173;39123 B12288.211;39448 B12288.174;39892 B12288.199;40017 B12288.175;29709 B12288.212;37250 B12288.180;39123 B12288.202;39448 B12288.181;35708 B12288.213;37614 B12288.182;39892 B12288.203;40017 B12288.183;36148 B12288.214;42064 B12288.188;42107 B12288.206;42187 B12288.189;42107 B12288.215;42187 B12288.190;42253 B12288.207;42313 B12288.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10276 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2786263) 67108864, degreeTerms% "10276 1;10277 -1;26100 -1;28543 -1;27956 -1;30008 -1;32597 -1;32863 -1;33419 -1;34049 -1;29709 -1;37250 -1;35708 -1;37614 -1;39123 -1;39448 -1;39892 -1;40017 -1;33333 -1;40971 -1;41125 -2;41209 -2;41907 -1;41932 -1;36148 -1;42064 -1;42107 -2;42187 -2;42253 -1;42313 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10277 B12288.159;26100 B12288.216;28543 B12288.168;27956 B12288.196;30008 B12288.169;32597 B12288.217;32863 B12288.170;33419 B12288.197;34049 B12288.171;29709 B12288.210;37250 B12288.172;35708 B12288.198;37614 B12288.173;39123 B12288.211;39448 B12288.174;39892 B12288.199;40017 B12288.175;33333 B12288.218;40971 B12288.184;41125 B12288.204;41209 B12288.185;41125 B12288.219;41209 B12288.186;41907 B12288.205;41932 B12288.187;36148 B12288.214;42064 B12288.188;42107 B12288.206;42187 B12288.189;42107 B12288.215;42187 B12288.190;42253 B12288.207;42313 B12288.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10276 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2786263) 67108864, degreeTerms% "10276 1;10277 -1;26100 -1;28543 -1;32597 -1;32863 -1;27956 -1;30008 -1;33419 -1;34049 -1;29709 -1;37250 -1;39123 -1;39448 -1;35708 -1;37614 -1;39892 -1;40017 -1;33333 -1;40971 -1;41125 -2;41209 -2;41907 -1;41932 -1;36148 -1;42064 -1;42107 -2;42187 -2;42253 -1;42313 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10277 B12288.159;26100 B12288.216;28543 B12288.168;27956 B12288.196;30008 B12288.169;32597 B12288.217;32863 B12288.170;33419 B12288.197;34049 B12288.171;29709 B12288.210;37250 B12288.172;35708 B12288.198;37614 B12288.173;39123 B12288.211;39448 B12288.174;39892 B12288.199;40017 B12288.175;33333 B12288.218;40971 B12288.184;41125 B12288.204;41209 B12288.185;41125 B12288.219;41209 B12288.186;41907 B12288.205;41932 B12288.187;36148 B12288.214;42064 B12288.188;42107 B12288.206;42187 B12288.189;42107 B12288.215;42187 B12288.190;42253 B12288.207;42313 B12288.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10281 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-5463413) 67108864, degreeTerms% "10281 1;10287 -1;18710 -1;20464 -1;20465 -1;21277 -1;27303 -1;29349 -1;29350 -1;31900 -1;28534 -1;29990 -1;32854 -1;34039 -1;37251 -1;37615 -1;39449 -1;40018 -1;28545 -1;32864 -1;30009 -1;34050 -1;37253 -1;39450 -1;37616 -1;40019 -1;40963 -1;41199 -1;41210 -1;41933 -1;42065 -1;42188 -1;42189 -1;42314 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10287 B12288.220;18710 B12288.160;20464 B12288.161;20465 B12288.162;21277 B12288.163;27303 B12288.164;29349 B12288.165;29350 B12288.166;31900 B12288.167;28534 B12288.168;29990 B12288.169;32854 B12288.170;34039 B12288.171;37251 B12288.172;37615 B12288.173;39449 B12288.174;40018 B12288.175;28545 B12288.176;32864 B12288.177;30009 B12288.178;34050 B12288.179;37253 B12288.180;39450 B12288.181;37616 B12288.182;40019 B12288.183;40963 B12288.184;41199 B12288.185;41210 B12288.186;41933 B12288.187;42065 B12288.188;42188 B12288.189;42189 B12288.190;42314 B12288.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10281 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-997421) 67108864, degreeTerms% "10281 1;10286 -1;19129 -1;20464 -1;21128 -1;21277 -1;27848 -1;29349 -1;31732 -1;31900 -1;27953 -1;29990 -1;33413 -1;34039 -1;35710 -1;37615 -1;39893 -1;40018 -1;32598 -1;32864 -1;33420 -1;34050 -1;39125 -1;39450 -1;39894 -1;40019 -1;41122 -1;41199 -1;41908 -1;41933 -1;42110 -1;42188 -1;42254 -1;42314 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10286 B12288.220;19129 B12288.192;20464 B12288.161;21128 B12288.193;21277 B12288.163;27848 B12288.194;29349 B12288.165;31732 B12288.195;31900 B12288.167;27953 B12288.196;29990 B12288.169;33413 B12288.197;34039 B12288.171;35710 B12288.198;37615 B12288.173;39893 B12288.199;40018 B12288.175;32598 B12288.200;32864 B12288.177;33420 B12288.201;34050 B12288.179;39125 B12288.202;39450 B12288.181;39894 B12288.203;40019 B12288.183;41122 B12288.204;41199 B12288.185;41908 B12288.221;41933 B12288.187;42110 B12288.206;42188 B12288.189;42254 B12288.207;42314 B12288.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10281 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-65997) 67108864, degreeTerms% "10281 1;10285 -1;19130 -1;20465 -1;21128 -1;21277 -1;27849 -1;29350 -1;31732 -1;31900 -1;32588 -1;32854 -1;33413 -1;34039 -1;39124 -1;39449 -1;39893 -1;40018 -1;27957 -1;30009 -1;33420 -1;34050 -1;35712 -1;37616 -1;39894 -1;40019 -1;41126 -1;41210 -1;41908 -1;41933 -1;42115 -1;42189 -1;42254 -1;42314 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10285 B12288.220;19130 B12288.222;20465 B12288.162;21128 B12288.193;21277 B12288.163;27849 B12288.209;29350 B12288.166;31732 B12288.195;31900 B12288.167;32588 B12288.217;32854 B12288.170;33413 B12288.197;34039 B12288.171;39124 B12288.211;39449 B12288.174;39893 B12288.199;40018 B12288.175;27957 B12288.223;30009 B12288.178;33420 B12288.201;34050 B12288.179;35712 B12288.213;37616 B12288.182;39894 B12288.203;40019 B12288.183;41126 B12288.224;41210 B12288.186;41908 B12288.221;41933 B12288.187;42115 B12288.215;42189 B12288.190;42254 B12288.207;42314 B12288.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10281 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2351549) 16777216, degreeTerms% "10281 1;10284 -1;25644 -1;27303 -1;27848 -1;29349 -1;27849 -1;29350 -1;31732 -1;31900 -1;29712 -1;37251 -1;35710 -1;37615 -1;39124 -1;39449 -1;39893 -1;40018 -1;29717 -1;37253 -1;39125 -1;39450 -1;35712 -1;37616 -1;39894 -1;40019 -1;36151 -1;42065 -1;42110 -1;42188 -1;42115 -1;42189 -1;42254 -1;42314 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10284 B12288.220;25644 B12288.208;27303 B12288.164;27848 B12288.194;29349 B12288.165;27849 B12288.209;29350 B12288.166;31732 B12288.195;31900 B12288.167;29712 B12288.210;37251 B12288.172;35710 B12288.198;37615 B12288.173;39124 B12288.211;39449 B12288.174;39893 B12288.199;40018 B12288.175;29717 B12288.212;37253 B12288.180;39125 B12288.202;39450 B12288.181;35712 B12288.213;37616 B12288.182;39894 B12288.203;40019 B12288.183;36151 B12288.214;42065 B12288.188;42110 B12288.206;42188 B12288.189;42115 B12288.215;42189 B12288.190;42254 B12288.207;42314 B12288.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10281 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (562173) 67108864, degreeTerms% "10281 1;10283 -1;26067 -1;28534 -1;27953 -1;29990 -1;32588 -1;32854 -1;33413 -1;34039 -1;29712 -1;37251 -1;35710 -1;37615 -1;39124 -1;39449 -1;39893 -1;40018 -1;33321 -1;40963 -1;41122 -1;41199 -1;41126 -1;41210 -1;41908 -1;41933 -1;36151 -1;42065 -1;42110 -1;42188 -1;42115 -1;42189 -1;42254 -1;42314 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10283 B12288.220;26067 B12288.216;28534 B12288.168;27953 B12288.196;29990 B12288.169;32588 B12288.217;32854 B12288.170;33413 B12288.197;34039 B12288.171;29712 B12288.210;37251 B12288.172;35710 B12288.198;37615 B12288.173;39124 B12288.211;39449 B12288.174;39893 B12288.199;40018 B12288.175;33321 B12288.218;40963 B12288.184;41122 B12288.204;41199 B12288.185;41126 B12288.224;41210 B12288.186;41908 B12288.221;41933 B12288.187;36151 B12288.214;42065 B12288.188;42110 B12288.206;42188 B12288.189;42115 B12288.215;42189 B12288.190;42254 B12288.207;42314 B12288.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 4 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10281 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-621979) 33554432, degreeTerms% "10281 1;10282 -1;26102 -1;28545 -1;32598 -1;32864 -1;27957 -1;30009 -1;33420 -1;34050 -1;29717 -1;37253 -1;39125 -1;39450 -1;35712 -1;37616 -1;39894 -1;40019 -1;33321 -1;40963 -1;41122 -1;41199 -1;41126 -1;41210 -1;41908 -1;41933 -1;36151 -1;42065 -1;42110 -1;42188 -1;42115 -1;42189 -1;42254 -1;42314 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10282 B12288.220;26102 B12288.225;28545 B12288.176;32598 B12288.200;32864 B12288.177;27957 B12288.223;30009 B12288.178;33420 B12288.201;34050 B12288.179;29717 B12288.212;37253 B12288.180;39125 B12288.202;39450 B12288.181;35712 B12288.213;37616 B12288.182;39894 B12288.203;40019 B12288.183;33321 B12288.218;40963 B12288.184;41122 B12288.204;41199 B12288.185;41126 B12288.224;41210 B12288.186;41908 B12288.221;41933 B12288.187;36151 B12288.214;42065 B12288.188;42110 B12288.206;42188 B12288.189;42115 B12288.215;42189 B12288.190;42254 B12288.207;42314 B12288.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10288 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2869173) 67108864, degreeTerms% "10288 1;10292 -1;18712 -1;20466 -2;21278 -1;27307 -1;29351 -2;31901 -1;28546 -2;29993 -2;32865 -2;34051 -2;37255 -2;37618 -2;39451 -2;40021 -2;40972 -1;41212 -2;41936 -1;42068 -1;42190 -2;42315 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10292 B12288.159;18712 B12288.160;20466 B12288.161;20466 B12288.162;21278 B12288.163;27307 B12288.164;29351 B12288.165;29351 B12288.166;31901 B12288.167;28546 B12288.168;29993 B12288.226;32865 B12288.170;34051 B12288.171;37255 B12288.172;37618 B12288.173;39451 B12288.174;40021 B12288.175;28546 B12288.176;32865 B12288.177;29993 B12288.227;34051 B12288.179;37255 B12288.180;39451 B12288.181;37618 B12288.182;40021 B12288.183;40972 B12288.184;41212 B12288.185;41212 B12288.186;41936 B12288.187;42068 B12288.188;42190 B12288.189;42190 B12288.190;42315 B12288.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10288 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2091061) 67108864, degreeTerms% "10288 1;10291 -1;19102 -1;20466 -1;21104 -1;21278 -1;27826 -1;29351 -1;31733 -1;31901 -1;27939 -1;29993 -1;33379 -2;34051 -2;35701 -1;37618 -1;39895 -2;40021 -2;32599 -1;32865 -1;39126 -1;39451 -1;41128 -1;41212 -1;41911 -1;41936 -1;42113 -1;42190 -1;42255 -1;42315 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10291 B12288.159;19102 B12288.192;20466 B12288.161;21104 B12288.193;21278 B12288.163;27826 B12288.194;29351 B12288.165;31733 B12288.195;31901 B12288.167;27939 B12288.196;29993 B12288.226;33379 B12288.197;34051 B12288.171;35701 B12288.198;37618 B12288.173;39895 B12288.199;40021 B12288.175;32599 B12288.200;32865 B12288.177;33379 B12288.201;34051 B12288.179;39126 B12288.202;39451 B12288.181;39895 B12288.203;40021 B12288.183;41128 B12288.204;41212 B12288.185;41911 B12288.205;41936 B12288.187;42113 B12288.206;42190 B12288.189;42255 B12288.207;42315 B12288.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10288 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2091061) 67108864, degreeTerms% "10288 1;10291 -1;19102 -1;20466 -1;21104 -1;21278 -1;27826 -1;29351 -1;31733 -1;31901 -1;32599 -1;32865 -1;33379 -2;34051 -2;39126 -1;39451 -1;39895 -2;40021 -2;27939 -1;29993 -1;35701 -1;37618 -1;41128 -1;41212 -1;41911 -1;41936 -1;42113 -1;42190 -1;42255 -1;42315 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10291 B12288.159;19102 B12288.192;20466 B12288.161;21104 B12288.193;21278 B12288.163;27826 B12288.194;29351 B12288.165;31733 B12288.195;31901 B12288.167;27939 B12288.196;29993 B12288.226;33379 B12288.197;34051 B12288.171;35701 B12288.198;37618 B12288.173;39895 B12288.199;40021 B12288.175;32599 B12288.200;32865 B12288.177;33379 B12288.201;34051 B12288.179;39126 B12288.202;39451 B12288.181;39895 B12288.203;40021 B12288.183;41128 B12288.204;41212 B12288.185;41911 B12288.205;41936 B12288.187;42113 B12288.206;42190 B12288.189;42255 B12288.207;42315 B12288.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10288 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (25803) 4194304, degreeTerms% "10288 1;10290 -1;25645 -1;27307 -1;27826 -2;29351 -2;31733 -1;31901 -1;29716 -2;37255 -2;35701 -2;37618 -2;39126 -2;39451 -2;39895 -2;40021 -2;36153 -1;42068 -1;42113 -2;42190 -2;42255 -1;42315 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10290 B12288.159;25645 B12288.208;27307 B12288.164;27826 B12288.194;29351 B12288.165;27826 B12288.209;29351 B12288.166;31733 B12288.195;31901 B12288.167;29716 B12288.210;37255 B12288.172;35701 B12288.198;37618 B12288.173;39126 B12288.211;39451 B12288.174;39895 B12288.199;40021 B12288.175;29716 B12288.212;37255 B12288.180;39126 B12288.202;39451 B12288.181;35701 B12288.213;37618 B12288.182;39895 B12288.203;40021 B12288.183;36153 B12288.214;42068 B12288.188;42113 B12288.206;42190 B12288.189;42113 B12288.215;42190 B12288.190;42255 B12288.207;42315 B12288.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10288 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1613475) 33554432, degreeTerms% "10288 1;10289 -1;26097 -1;28546 -1;27939 -1;29993 -1;32599 -1;32865 -1;33379 -1;34051 -1;29716 -1;37255 -1;35701 -1;37618 -1;39126 -1;39451 -1;39895 -1;40021 -1;33334 -1;40972 -1;41128 -2;41212 -2;41911 -1;41936 -1;36153 -1;42068 -1;42113 -2;42190 -2;42255 -1;42315 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10289 B12288.159;26097 B12288.216;28546 B12288.168;27939 B12288.196;29993 B12288.226;32599 B12288.217;32865 B12288.170;33379 B12288.197;34051 B12288.171;29716 B12288.210;37255 B12288.172;35701 B12288.198;37618 B12288.173;39126 B12288.211;39451 B12288.174;39895 B12288.199;40021 B12288.175;33334 B12288.218;40972 B12288.184;41128 B12288.204;41212 B12288.185;41128 B12288.219;41212 B12288.186;41911 B12288.205;41936 B12288.187;36153 B12288.214;42068 B12288.188;42113 B12288.206;42190 B12288.189;42113 B12288.215;42190 B12288.190;42255 B12288.207;42315 B12288.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10288 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (1613475) 33554432, degreeTerms% "10288 1;10289 -1;26097 -1;28546 -1;32599 -1;32865 -1;27939 -1;29993 -1;33379 -1;34051 -1;29716 -1;37255 -1;39126 -1;39451 -1;35701 -1;37618 -1;39895 -1;40021 -1;33334 -1;40972 -1;41128 -2;41212 -2;41911 -1;41936 -1;36153 -1;42068 -1;42113 -2;42190 -2;42255 -1;42315 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10289 B12288.159;26097 B12288.216;28546 B12288.168;27939 B12288.196;29993 B12288.226;32599 B12288.217;32865 B12288.170;33379 B12288.197;34051 B12288.171;29716 B12288.210;37255 B12288.172;35701 B12288.198;37618 B12288.173;39126 B12288.211;39451 B12288.174;39895 B12288.199;40021 B12288.175;33334 B12288.218;40972 B12288.184;41128 B12288.204;41212 B12288.185;41128 B12288.219;41212 B12288.186;41911 B12288.205;41936 B12288.187;36153 B12288.214;42068 B12288.188;42113 B12288.206;42190 B12288.189;42113 B12288.215;42190 B12288.190;42255 B12288.207;42315 B12288.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10293 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-309159) 8388608, degreeTerms% "10293 1;10299 -1;18713 -1;20467 -1;20469 -1;21279 -1;27305 -1;29352 -1;29355 -1;31902 -1;28547 -1;30002 -1;32866 -1;34053 -1;37254 -1;37606 -1;39452 -1;40022 -1;28551 -1;32869 -1;30013 -1;34057 -1;37257 -1;39455 -1;37622 -1;40027 -1;40974 -1;41213 -1;41218 -1;41937 -1;42069 -1;42191 -1;42193 -1;42316 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10299 B12288.220;18713 B12288.160;20467 B12288.161;20469 B12288.162;21279 B12288.163;27305 B12288.164;29352 B12288.165;29355 B12288.166;31902 B12288.167;28547 B12288.168;30002 B12288.226;32866 B12288.170;34053 B12288.171;37254 B12288.172;37606 B12288.228;39452 B12288.174;40022 B12288.175;28551 B12288.176;32869 B12288.177;30013 B12288.178;34057 B12288.179;37257 B12288.180;39455 B12288.181;37622 B12288.182;40027 B12288.183;40974 B12288.184;41213 B12288.185;41218 B12288.186;41937 B12288.187;42069 B12288.188;42191 B12288.189;42193 B12288.190;42316 B12288.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12368
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12384

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10293 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1141735) 67108864, degreeTerms% "10293 1;10298 -1;19110 -1;20467 -1;21112 -1;21279 -1;27817 -1;29352 -1;31734 -1;31902 -1;27941 -1;30002 -1;33398 -1;34053 -1;35687 -1;37606 -1;39896 -1;40022 -1;32604 -1;32869 -1;33423 -1;34057 -1;39130 -1;39455 -1;39899 -1;40027 -1;41129 -1;41213 -1;41912 -1;41937 -1;42091 -1;42191 -1;42256 -1;42316 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10298 B12288.220;19110 B12288.192;20467 B12288.161;21112 B12288.193;21279 B12288.163;27817 B12288.194;29352 B12288.165;31734 B12288.195;31902 B12288.167;27941 B12288.229;30002 B12288.226;33398 B12288.197;34053 B12288.171;35687 B12288.198;37606 B12288.228;39896 B12288.199;40022 B12288.175;32604 B12288.200;32869 B12288.177;33423 B12288.201;34057 B12288.179;39130 B12288.202;39455 B12288.181;39899 B12288.203;40027 B12288.183;41129 B12288.204;41213 B12288.185;41912 B12288.205;41937 B12288.187;42091 B12288.206;42191 B12288.189;42256 B12288.207;42316 B12288.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10293 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1882095) 67108864, degreeTerms% "10293 1;10297 -1;19131 -1;20469 -1;21112 -1;21279 -1;27850 -1;29355 -1;31734 -1;31902 -1;32600 -1;32866 -1;33398 -1;34053 -1;39127 -1;39452 -1;39896 -1;40022 -1;27960 -1;30013 -1;33423 -1;34057 -1;35709 -1;37622 -1;39899 -1;40027 -1;41134 -1;41218 -1;41912 -1;41937 -1;42108 -1;42193 -1;42256 -1;42316 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10297 B12288.220;19131 B12288.222;20469 B12288.162;21112 B12288.193;21279 B12288.163;27850 B12288.209;29355 B12288.166;31734 B12288.195;31902 B12288.167;32600 B12288.217;32866 B12288.170;33398 B12288.197;34053 B12288.171;39127 B12288.211;39452 B12288.174;39896 B12288.199;40022 B12288.175;27960 B12288.223;30013 B12288.178;33423 B12288.201;34057 B12288.179;35709 B12288.213;37622 B12288.182;39899 B12288.203;40027 B12288.183;41134 B12288.219;41218 B12288.186;41912 B12288.205;41937 B12288.187;42108 B12288.215;42193 B12288.190;42256 B12288.207;42316 B12288.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10293 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-193897) 4194304, degreeTerms% "10293 1;10296 -1;25642 -1;27305 -1;27817 -1;29352 -1;27850 -1;29355 -1;31734 -1;31902 -1;29700 -1;37254 -1;35687 -1;37606 -1;39127 -1;39452 -1;39896 -1;40022 -1;29710 -1;37257 -1;39130 -1;39455 -1;35709 -1;37622 -1;39899 -1;40027 -1;36142 -1;42069 -1;42091 -1;42191 -1;42108 -1;42193 -1;42256 -1;42316 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10296 B12288.220;25642 B12288.208;27305 B12288.164;27817 B12288.194;29352 B12288.165;27850 B12288.209;29355 B12288.166;31734 B12288.195;31902 B12288.167;29700 B12288.210;37254 B12288.172;35687 B12288.198;37606 B12288.228;39127 B12288.211;39452 B12288.174;39896 B12288.199;40022 B12288.175;29710 B12288.212;37257 B12288.180;39130 B12288.202;39455 B12288.181;35709 B12288.213;37622 B12288.182;39899 B12288.203;40027 B12288.183;36142 B12288.214;42069 B12288.188;42091 B12288.206;42191 B12288.189;42108 B12288.215;42193 B12288.190;42256 B12288.207;42316 B12288.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10293 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (141447) 16777216, degreeTerms% "10293 1;10295 -1;26088 -1;28547 -1;27941 -1;30002 -1;32600 -1;32866 -1;33398 -1;34053 -1;29700 -1;37254 -1;35687 -1;37606 -1;39127 -1;39452 -1;39896 -1;40022 -1;33331 -1;40974 -1;41129 -1;41213 -1;41134 -1;41218 -1;41912 -1;41937 -1;36142 -1;42069 -1;42091 -1;42191 -1;42108 -1;42193 -1;42256 -1;42316 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10295 B12288.220;26088 B12288.216;28547 B12288.168;27941 B12288.229;30002 B12288.226;32600 B12288.217;32866 B12288.170;33398 B12288.197;34053 B12288.171;29700 B12288.210;37254 B12288.172;35687 B12288.198;37606 B12288.228;39127 B12288.211;39452 B12288.174;39896 B12288.199;40022 B12288.175;33331 B12288.218;40974 B12288.184;41129 B12288.204;41213 B12288.185;41134 B12288.219;41218 B12288.186;41912 B12288.205;41937 B12288.187;36142 B12288.214;42069 B12288.188;42091 B12288.206;42191 B12288.189;42108 B12288.215;42193 B12288.190;42256 B12288.207;42316 B12288.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10293 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1150457) 67108864, degreeTerms% "10293 1;10294 -1;26101 -1;28551 -1;32604 -1;32869 -1;27960 -1;30013 -1;33423 -1;34057 -1;29710 -1;37257 -1;39130 -1;39455 -1;35709 -1;37622 -1;39899 -1;40027 -1;33331 -1;40974 -1;41129 -1;41213 -1;41134 -1;41218 -1;41912 -1;41937 -1;36142 -1;42069 -1;42091 -1;42191 -1;42108 -1;42193 -1;42256 -1;42316 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10294 B12288.220;26101 B12288.225;28551 B12288.176;32604 B12288.200;32869 B12288.177;27960 B12288.223;30013 B12288.178;33423 B12288.201;34057 B12288.179;29710 B12288.212;37257 B12288.180;39130 B12288.202;39455 B12288.181;35709 B12288.213;37622 B12288.182;39899 B12288.203;40027 B12288.183;33331 B12288.218;40974 B12288.184;41129 B12288.204;41213 B12288.185;41134 B12288.219;41218 B12288.186;41912 B12288.205;41937 B12288.187;36142 B12288.214;42069 B12288.188;42091 B12288.206;42191 B12288.189;42108 B12288.215;42193 B12288.190;42256 B12288.207;42316 B12288.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10300 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-5770935) 33554432, degreeTerms% "10300 1;10306 -1;18714 -1;20468 -1;20470 -1;21281 -1;27308 -1;29354 -1;29356 -1;31904 -1;28548 -1;30011 -1;32867 -1;34054 -1;37256 -1;37619 -1;39453 -1;40023 -1;28549 -1;32868 -1;30012 -1;34056 -1;37259 -1;39456 -1;37623 -1;40028 -1;40973 -1;41214 -1;41217 -1;41938 -1;42070 -1;42192 -1;42194 -1;42317 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10306 B12288.220;18714 B12288.160;20468 B12288.161;20470 B12288.162;21281 B12288.163;27308 B12288.164;29354 B12288.165;29356 B12288.166;31904 B12288.167;28548 B12288.168;30011 B12288.169;32867 B12288.170;34054 B12288.171;37256 B12288.172;37619 B12288.173;39453 B12288.174;40023 B12288.175;28549 B12288.176;32868 B12288.177;30012 B12288.178;34056 B12288.179;37259 B12288.180;39456 B12288.181;37623 B12288.182;40028 B12288.183;40973 B12288.184;41214 B12288.185;41217 B12288.186;41938 B12288.187;42070 B12288.188;42192 B12288.189;42194 B12288.190;42317 B12288.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10300 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1011657) 16777216, degreeTerms% "10300 1;10305 -1;19117 -1;20468 -1;21119 -1;21281 -1;27841 -1;29354 -1;31736 -1;31904 -1;27949 -1;30011 -1;33406 -1;34054 -1;35694 -1;37619 -1;39897 -1;40023 -1;32602 -1;32868 -1;33421 -1;34056 -1;39131 -1;39456 -1;39900 -1;40028 -1;41130 -1;41214 -1;41913 -1;41938 -1;42112 -1;42192 -1;42257 -1;42317 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10305 B12288.220;19117 B12288.192;20468 B12288.161;21119 B12288.193;21281 B12288.163;27841 B12288.194;29354 B12288.165;31736 B12288.195;31904 B12288.167;27949 B12288.229;30011 B12288.169;33406 B12288.197;34054 B12288.171;35694 B12288.198;37619 B12288.173;39897 B12288.199;40023 B12288.175;32602 B12288.200;32868 B12288.177;33421 B12288.201;34056 B12288.179;39131 B12288.202;39456 B12288.181;39900 B12288.203;40028 B12288.183;41130 B12288.204;41214 B12288.185;41913 B12288.205;41938 B12288.187;42112 B12288.206;42192 B12288.189;42257 B12288.207;42317 B12288.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10300 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-1634493) 33554432, degreeTerms% "10300 1;10304 -1;19132 -1;20470 -1;21119 -1;21281 -1;27852 -1;29356 -1;31736 -1;31904 -1;32601 -1;32867 -1;33406 -1;34054 -1;39128 -1;39453 -1;39897 -1;40023 -1;27958 -1;30012 -1;33421 -1;34056 -1;35711 -1;37623 -1;39900 -1;40028 -1;41133 -1;41217 -1;41913 -1;41938 -1;42111 -1;42194 -1;42257 -1;42317 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10304 B12288.220;19132 B12288.222;20470 B12288.162;21119 B12288.193;21281 B12288.163;27852 B12288.209;29356 B12288.166;31736 B12288.195;31904 B12288.167;32601 B12288.217;32867 B12288.170;33406 B12288.197;34054 B12288.171;39128 B12288.211;39453 B12288.174;39897 B12288.199;40023 B12288.175;27958 B12288.223;30012 B12288.178;33421 B12288.201;34056 B12288.179;35711 B12288.213;37623 B12288.182;39900 B12288.203;40028 B12288.183;41133 B12288.230;41217 B12288.186;41913 B12288.205;41938 B12288.187;42111 B12288.215;42194 B12288.190;42257 B12288.207;42317 B12288.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10300 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-3178525) 33554432, degreeTerms% "10300 1;10303 -1;25646 -1;27308 -1;27841 -1;29354 -1;27852 -1;29356 -1;31736 -1;31904 -1;29715 -1;37256 -1;35694 -1;37619 -1;39128 -1;39453 -1;39897 -1;40023 -1;29713 -1;37259 -1;39131 -1;39456 -1;35711 -1;37623 -1;39900 -1;40028 -1;36150 -1;42070 -1;42112 -1;42192 -1;42111 -1;42194 -1;42257 -1;42317 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10303 B12288.220;25646 B12288.208;27308 B12288.164;27841 B12288.194;29354 B12288.165;27852 B12288.209;29356 B12288.166;31736 B12288.195;31904 B12288.167;29715 B12288.210;37256 B12288.172;35694 B12288.198;37619 B12288.173;39128 B12288.211;39453 B12288.174;39897 B12288.199;40023 B12288.175;29713 B12288.212;37259 B12288.180;39131 B12288.202;39456 B12288.181;35711 B12288.213;37623 B12288.182;39900 B12288.203;40028 B12288.183;36150 B12288.231;42070 B12288.188;42112 B12288.206;42192 B12288.189;42111 B12288.215;42194 B12288.190;42257 B12288.207;42317 B12288.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10300 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (8264251) 67108864, degreeTerms% "10300 1;10302 -1;26093 -1;28548 -1;27949 -1;30011 -1;32601 -1;32867 -1;33406 -1;34054 -1;29715 -1;37256 -1;35694 -1;37619 -1;39128 -1;39453 -1;39897 -1;40023 -1;33313 -1;40973 -1;41130 -1;41214 -1;41133 -1;41217 -1;41913 -1;41938 -1;36150 -1;42070 -1;42112 -1;42192 -1;42111 -1;42194 -1;42257 -1;42317 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10302 B12288.220;26093 B12288.216;28548 B12288.168;27949 B12288.229;30011 B12288.169;32601 B12288.217;32867 B12288.170;33406 B12288.197;34054 B12288.171;29715 B12288.210;37256 B12288.172;35694 B12288.198;37619 B12288.173;39128 B12288.211;39453 B12288.174;39897 B12288.199;40023 B12288.175;33313 B12288.232;40973 B12288.184;41130 B12288.204;41214 B12288.185;41133 B12288.230;41217 B12288.186;41913 B12288.205;41938 B12288.187;36150 B12288.231;42070 B12288.188;42112 B12288.206;42192 B12288.189;42111 B12288.215;42194 B12288.190;42257 B12288.207;42317 B12288.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10300 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-739103) 33554432, degreeTerms% "10300 1;10301 -1;26075 -1;28549 -1;32602 -1;32868 -1;27958 -1;30012 -1;33421 -1;34056 -1;29713 -1;37259 -1;39131 -1;39456 -1;35711 -1;37623 -1;39900 -1;40028 -1;33313 -1;40973 -1;41130 -1;41214 -1;41133 -1;41217 -1;41913 -1;41938 -1;36150 -1;42070 -1;42112 -1;42192 -1;42111 -1;42194 -1;42257 -1;42317 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10301 B12288.220;26075 B12288.225;28549 B12288.176;32602 B12288.200;32868 B12288.177;27958 B12288.223;30012 B12288.178;33421 B12288.201;34056 B12288.179;29713 B12288.212;37259 B12288.180;39131 B12288.202;39456 B12288.181;35711 B12288.213;37623 B12288.182;39900 B12288.203;40028 B12288.183;33313 B12288.232;40973 B12288.184;41130 B12288.204;41214 B12288.185;41133 B12288.230;41217 B12288.186;41913 B12288.205;41938 B12288.187;36150 B12288.231;42070 B12288.188;42112 B12288.206;42192 B12288.189;42111 B12288.215;42194 B12288.190;42257 B12288.207;42317 B12288.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10307 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (2048983) 67108864, degreeTerms% "10307 1;10313 -1;18715 -1;20471 -1;20478 -1;21282 -1;27309 -1;29368 -1;29377 -1;31906 -1;28533 -1;29988 -1;32852 -1;34038 -1;37261 -1;37624 -1;39459 -1;40029 -1;28560 -1;32871 -1;30015 -1;34059 -1;37280 -1;39469 -1;37632 -1;40040 -1;40961 -1;41198 -1;41219 -1;41939 -1;42071 -1;42195 -1;42202 -1;42318 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10313 B12288.220;18715 B12288.160;20471 B12288.161;20478 B12288.162;21282 B12288.163;27309 B12288.164;29368 B12288.165;29377 B12288.166;31906 B12288.167;28533 B12288.168;29988 B12288.169;32852 B12288.170;34038 B12288.171;37261 B12288.172;37624 B12288.173;39459 B12288.174;40029 B12288.175;28560 B12288.176;32871 B12288.177;30015 B12288.178;34059 B12288.179;37280 B12288.180;39469 B12288.181;37632 B12288.182;40040 B12288.183;40961 B12288.184;41198 B12288.185;41219 B12288.186;41939 B12288.187;42071 B12288.188;42195 B12288.189;42202 B12288.190;42318 B12288.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10307 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (783815) 67108864, degreeTerms% "10307 1;10312 -1;19133 -1;20471 -1;21129 -1;21282 -1;27853 -1;29368 -1;31738 -1;31906 -1;27952 -1;29988 -1;33412 -1;34038 -1;35719 -1;37624 -1;39901 -1;40029 -1;32606 -1;32871 -1;33425 -1;34059 -1;39144 -1;39469 -1;39909 -1;40040 -1;41121 -1;41198 -1;41907 -1;41939 -1;42123 -1;42195 -1;42258 -1;42318 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10312 B12288.220;19133 B12288.192;20471 B12288.161;21129 B12288.193;21282 B12288.163;27853 B12288.194;29368 B12288.165;31738 B12288.195;31906 B12288.167;27952 B12288.196;29988 B12288.169;33412 B12288.197;34038 B12288.171;35719 B12288.198;37624 B12288.173;39901 B12288.199;40029 B12288.175;32606 B12288.200;32871 B12288.177;33425 B12288.201;34059 B12288.179;39144 B12288.202;39469 B12288.181;39909 B12288.203;40040 B12288.183;41121 B12288.233;41198 B12288.185;41907 B12288.234;41939 B12288.187;42123 B12288.235;42195 B12288.189;42258 B12288.207;42318 B12288.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10307 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (1231263) 33554432, degreeTerms% "10307 1;10311 -1;19137 -1;20478 -1;21129 -1;21282 -1;27858 -1;29377 -1;31738 -1;31906 -1;32587 -1;32852 -1;33412 -1;34038 -1;39134 -1;39459 -1;39901 -1;40029 -1;27961 -1;30015 -1;33425 -1;34059 -1;35725 -1;37632 -1;39909 -1;40040 -1;41125 -1;41219 -1;41907 -1;41939 -1;42126 -1;42202 -1;42258 -1;42318 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10311 B12288.220;19137 B12288.222;20478 B12288.162;21129 B12288.193;21282 B12288.163;27858 B12288.209;29377 B12288.166;31738 B12288.195;31906 B12288.167;32587 B12288.217;32852 B12288.170;33412 B12288.197;34038 B12288.171;39134 B12288.211;39459 B12288.174;39901 B12288.199;40029 B12288.175;27961 B12288.223;30015 B12288.178;33425 B12288.201;34059 B12288.179;35725 B12288.213;37632 B12288.182;39909 B12288.203;40040 B12288.183;41125 B12288.224;41219 B12288.186;41907 B12288.234;41939 B12288.187;42126 B12288.236;42202 B12288.190;42258 B12288.207;42318 B12288.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10307 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-722937) 67108864, degreeTerms% "10307 1;10310 -1;25659 -1;27309 -1;27853 -1;29368 -1;27858 -1;29377 -1;31738 -1;31906 -1;29733 -1;37261 -1;35719 -1;37624 -1;39134 -1;39459 -1;39901 -1;40029 -1;29753 -1;37280 -1;39144 -1;39469 -1;35725 -1;37632 -1;39909 -1;40040 -1;36159 -1;42071 -1;42123 -1;42195 -1;42126 -1;42202 -1;42258 -1;42318 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10310 B12288.220;25659 B12288.208;27309 B12288.164;27853 B12288.194;29368 B12288.165;27858 B12288.209;29377 B12288.166;31738 B12288.195;31906 B12288.167;29733 B12288.210;37261 B12288.172;35719 B12288.198;37624 B12288.173;39134 B12288.211;39459 B12288.174;39901 B12288.199;40029 B12288.175;29753 B12288.212;37280 B12288.180;39144 B12288.202;39469 B12288.181;35725 B12288.213;37632 B12288.182;39909 B12288.203;40040 B12288.183;36159 B12288.214;42071 B12288.188;42123 B12288.235;42195 B12288.189;42126 B12288.236;42202 B12288.190;42258 B12288.207;42318 B12288.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10307 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3960611) 67108864, degreeTerms% "10307 1;10309 -1;26061 -1;28533 -1;27952 -1;29988 -1;32587 -1;32852 -1;33412 -1;34038 -1;29733 -1;37261 -1;35719 -1;37624 -1;39134 -1;39459 -1;39901 -1;40029 -1;33315 -1;40961 -1;41121 -1;41198 -1;41125 -1;41219 -1;41907 -1;41939 -1;36159 -1;42071 -1;42123 -1;42195 -1;42126 -1;42202 -1;42258 -1;42318 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10309 B12288.220;26061 B12288.216;28533 B12288.168;27952 B12288.196;29988 B12288.169;32587 B12288.217;32852 B12288.170;33412 B12288.197;34038 B12288.171;29733 B12288.210;37261 B12288.172;35719 B12288.198;37624 B12288.173;39134 B12288.211;39459 B12288.174;39901 B12288.199;40029 B12288.175;33315 B12288.218;40961 B12288.184;41121 B12288.233;41198 B12288.185;41125 B12288.224;41219 B12288.186;41907 B12288.234;41939 B12288.187;36159 B12288.214;42071 B12288.188;42123 B12288.235;42195 B12288.189;42126 B12288.236;42202 B12288.190;42258 B12288.207;42318 B12288.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12384
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows12400

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10307 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-1823925) 33554432, degreeTerms% "10307 1;10308 -1;26105 -1;28560 -1;32606 -1;32871 -1;27961 -1;30015 -1;33425 -1;34059 -1;29753 -1;37280 -1;39144 -1;39469 -1;35725 -1;37632 -1;39909 -1;40040 -1;33315 -1;40961 -1;41121 -1;41198 -1;41125 -1;41219 -1;41907 -1;41939 -1;36159 -1;42071 -1;42123 -1;42195 -1;42126 -1;42202 -1;42258 -1;42318 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10308 B12288.220;26105 B12288.225;28560 B12288.176;32606 B12288.200;32871 B12288.177;27961 B12288.223;30015 B12288.178;33425 B12288.201;34059 B12288.179;29753 B12288.212;37280 B12288.180;39144 B12288.202;39469 B12288.181;35725 B12288.213;37632 B12288.182;39909 B12288.203;40040 B12288.183;33315 B12288.218;40961 B12288.184;41121 B12288.233;41198 B12288.185;41125 B12288.224;41219 B12288.186;41907 B12288.234;41939 B12288.187;36159 B12288.214;42071 B12288.188;42123 B12288.235;42195 B12288.189;42126 B12288.236;42202 B12288.190;42258 B12288.207;42318 B12288.191"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10314 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-9533753) 67108864, degreeTerms% "10314 1;10318 -1;18716 -1;20472 -2;21283 -1;27310 -1;29369 -2;31907 -1;28536 -2;29991 -2;32855 -2;34040 -2;37263 -2;37625 -2;39460 -2;40030 -2;40962 -1;41200 -2;41940 -1;42072 -1;42196 -2;42319 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10318 B12288.159;18716 B12288.160;20472 B12288.161;20472 B12288.162;21283 B12288.163;27310 B12288.164;29369 B12288.165;29369 B12288.166;31907 B12288.167;28536 B12288.168;29991 B12288.169;32855 B12288.170;34040 B12288.171;37263 B12288.172;37625 B12288.173;39460 B12288.174;40030 B12288.175;28536 B12288.176;32855 B12288.177;29991 B12288.178;34040 B12288.179;37263 B12288.180;39460 B12288.181;37625 B12288.182;40030 B12288.183;40962 B12288.184;41200 B12288.185;41200 B12288.186;41940 B12288.187;42072 B12288.188;42196 B12288.189;42196 B12288.190;42319 B12288.191"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10314 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (406927) 16777216, degreeTerms% "10314 1;10317 -1;19134 -1;20472 -1;21130 -1;21283 -1;27854 -1;29369 -1;31739 -1;31907 -1;27954 -1;29991 -1;33414 -2;34040 -2;35721 -1;37625 -1;39902 -2;40030 -2;32589 -1;32855 -1;39135 -1;39460 -1;41122 -1;41200 -1;41908 -1;41940 -1;42124 -1;42196 -1;42259 -1;42319 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10317 B12288.159;19134 B12288.192;20472 B12288.161;21130 B12288.193;21283 B12288.163;27854 B12288.194;29369 B12288.165;31739 B12288.195;31907 B12288.167;27954 B12288.196;29991 B12288.169;33414 B12288.197;34040 B12288.171;35721 B12288.198;37625 B12288.173;39902 B12288.199;40030 B12288.175;32589 B12288.200;32855 B12288.177;33414 B12288.201;34040 B12288.179;39135 B12288.202;39460 B12288.181;39902 B12288.203;40030 B12288.183;41122 B12288.237;41200 B12288.185;41908 B12288.234;41940 B12288.187;42124 B12288.235;42196 B12288.189;42259 B12288.207;42319 B12288.191"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10314 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (406927) 16777216, degreeTerms% "10314 1;10317 -1;19134 -1;20472 -1;21130 -1;21283 -1;27854 -1;29369 -1;31739 -1;31907 -1;32589 -1;32855 -1;33414 -2;34040 -2;39135 -1;39460 -1;39902 -2;40030 -2;27954 -1;29991 -1;35721 -1;37625 -1;41122 -1;41200 -1;41908 -1;41940 -1;42124 -1;42196 -1;42259 -1;42319 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10317 B12288.159;19134 B12288.192;20472 B12288.161;21130 B12288.193;21283 B12288.163;27854 B12288.194;29369 B12288.165;31739 B12288.195;31907 B12288.167;27954 B12288.196;29991 B12288.169;33414 B12288.197;34040 B12288.171;35721 B12288.198;37625 B12288.173;39902 B12288.199;40030 B12288.175;32589 B12288.200;32855 B12288.177;33414 B12288.201;34040 B12288.179;39135 B12288.202;39460 B12288.181;39902 B12288.203;40030 B12288.183;41122 B12288.237;41200 B12288.185;41908 B12288.234;41940 B12288.187;42124 B12288.235;42196 B12288.189;42259 B12288.207;42319 B12288.191"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10314 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-10474913) 67108864, degreeTerms% "10314 1;10316 -1;25660 -1;27310 -1;27854 -2;29369 -2;31739 -1;31907 -1;29738 -2;37263 -2;35721 -2;37625 -2;39135 -2;39460 -2;39902 -2;40030 -2;36161 -1;42072 -1;42124 -2;42196 -2;42259 -1;42319 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10316 B12288.159;25660 B12288.208;27310 B12288.164;27854 B12288.194;29369 B12288.165;27854 B12288.209;29369 B12288.166;31739 B12288.195;31907 B12288.167;29738 B12288.210;37263 B12288.172;35721 B12288.198;37625 B12288.173;39135 B12288.211;39460 B12288.174;39902 B12288.199;40030 B12288.175;29738 B12288.212;37263 B12288.180;39135 B12288.202;39460 B12288.181;35721 B12288.213;37625 B12288.182;39902 B12288.203;40030 B12288.183;36161 B12288.214;42072 B12288.188;42124 B12288.235;42196 B12288.189;42124 B12288.236;42196 B12288.190;42259 B12288.207;42319 B12288.191"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10314 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2274575) 67108864, degreeTerms% "10314 1;10315 -1;26069 -1;28536 -1;27954 -1;29991 -1;32589 -1;32855 -1;33414 -1;34040 -1;29738 -1;37263 -1;35721 -1;37625 -1;39135 -1;39460 -1;39902 -1;40030 -1;33317 -1;40962 -1;41122 -2;41200 -2;41908 -1;41940 -1;36161 -1;42072 -1;42124 -2;42196 -2;42259 -1;42319 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10315 B12288.159;26069 B12288.216;28536 B12288.168;27954 B12288.196;29991 B12288.169;32589 B12288.217;32855 B12288.170;33414 B12288.197;34040 B12288.171;29738 B12288.210;37263 B12288.172;35721 B12288.198;37625 B12288.173;39135 B12288.211;39460 B12288.174;39902 B12288.199;40030 B12288.175;33317 B12288.218;40962 B12288.184;41122 B12288.237;41200 B12288.185;41122 B12288.224;41200 B12288.186;41908 B12288.234;41940 B12288.187;36161 B12288.214;42072 B12288.188;42124 B12288.235;42196 B12288.189;42124 B12288.236;42196 B12288.190;42259 B12288.207;42319 B12288.191"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10314 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2274575) 67108864, degreeTerms% "10314 1;10315 -1;26069 -1;28536 -1;32589 -1;32855 -1;27954 -1;29991 -1;33414 -1;34040 -1;29738 -1;37263 -1;39135 -1;39460 -1;35721 -1;37625 -1;39902 -1;40030 -1;33317 -1;40962 -1;41122 -2;41200 -2;41908 -1;41940 -1;36161 -1;42072 -1;42124 -2;42196 -2;42259 -1;42319 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10315 B12288.159;26069 B12288.216;28536 B12288.168;27954 B12288.196;29991 B12288.169;32589 B12288.217;32855 B12288.170;33414 B12288.197;34040 B12288.171;29738 B12288.210;37263 B12288.172;35721 B12288.198;37625 B12288.173;39135 B12288.211;39460 B12288.174;39902 B12288.199;40030 B12288.175;33317 B12288.218;40962 B12288.184;41122 B12288.237;41200 B12288.185;41122 B12288.224;41200 B12288.186;41908 B12288.234;41940 B12288.187;36161 B12288.214;42072 B12288.188;42124 B12288.235;42196 B12288.189;42124 B12288.236;42196 B12288.190;42259 B12288.207;42319 B12288.191"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10319 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2389795) 33554432, degreeTerms% "10319 1;10325 -1;18718 -1;20473 -1;20480 -1;21284 -1;27315 -1;29370 -1;29378 -1;31908 -1;28537 -1;29992 -1;32856 -1;34041 -1;37265 -1;37626 -1;39461 -1;40032 -1;28561 -1;32872 -1;29995 -1;34060 -1;37282 -1;39470 -1;37627 -1;40042 -1;40964 -1;41202 -1;41221 -1;41945 -1;42075 -1;42197 -1;42203 -1;42320 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10325 B12288.220;18718 B12288.160;20473 B12288.161;20480 B12288.162;21284 B12288.163;27315 B12288.164;29370 B12288.165;29378 B12288.166;31908 B12288.167;28537 B12288.168;29992 B12288.169;32856 B12288.170;34041 B12288.171;37265 B12288.172;37626 B12288.173;39461 B12288.174;40032 B12288.175;28561 B12288.176;32872 B12288.177;29995 B12288.227;34060 B12288.179;37282 B12288.180;39470 B12288.181;37627 B12288.238;40042 B12288.183;40964 B12288.184;41202 B12288.185;41221 B12288.186;41945 B12288.187;42075 B12288.188;42197 B12288.189;42203 B12288.190;42320 B12288.191"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10319 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (1949745) 67108864, degreeTerms% "10319 1;10324 -1;19103 -1;20473 -1;21105 -1;21284 -1;27827 -1;29370 -1;31740 -1;31908 -1;27938 -1;29992 -1;33378 -1;34041 -1;35704 -1;37626 -1;39903 -1;40032 -1;32607 -1;32872 -1;33380 -1;34060 -1;39145 -1;39470 -1;39910 -1;40042 -1;41123 -1;41202 -1;41909 -1;41945 -1;42125 -1;42197 -1;42260 -1;42320 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10324 B12288.220;19103 B12288.192;20473 B12288.161;21105 B12288.193;21284 B12288.163;27827 B12288.194;29370 B12288.165;31740 B12288.195;31908 B12288.167;27938 B12288.196;29992 B12288.169;33378 B12288.197;34041 B12288.171;35704 B12288.198;37626 B12288.173;39903 B12288.199;40032 B12288.175;32607 B12288.200;32872 B12288.177;33380 B12288.201;34060 B12288.179;39145 B12288.202;39470 B12288.181;39910 B12288.203;40042 B12288.183;41123 B12288.237;41202 B12288.185;41909 B12288.234;41945 B12288.187;42125 B12288.235;42197 B12288.189;42260 B12288.207;42320 B12288.191"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10319 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-61611) 16777216, degreeTerms% "10319 1;10323 -1;19104 -1;20480 -1;21105 -1;21284 -1;27828 -1;29378 -1;31740 -1;31908 -1;32590 -1;32856 -1;33378 -1;34041 -1;39136 -1;39461 -1;39903 -1;40032 -1;27940 -1;29995 -1;33380 -1;34060 -1;35707 -1;37627 -1;39910 -1;40042 -1;41127 -1;41221 -1;41909 -1;41945 -1;42127 -1;42203 -1;42260 -1;42320 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10323 B12288.220;19104 B12288.222;20480 B12288.162;21105 B12288.193;21284 B12288.163;27828 B12288.209;29378 B12288.166;31740 B12288.195;31908 B12288.167;32590 B12288.217;32856 B12288.170;33378 B12288.197;34041 B12288.171;39136 B12288.211;39461 B12288.174;39903 B12288.199;40032 B12288.175;27940 B12288.223;29995 B12288.227;33380 B12288.201;34060 B12288.179;35707 B12288.213;37627 B12288.238;39910 B12288.203;40042 B12288.183;41127 B12288.224;41221 B12288.186;41909 B12288.234;41945 B12288.187;42127 B12288.236;42203 B12288.190;42260 B12288.207;42320 B12288.191"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10319 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-410193) 8388608, degreeTerms% "10319 1;10322 -1;25661 -1;27315 -1;27827 -1;29370 -1;27828 -1;29378 -1;31740 -1;31908 -1;29737 -1;37265 -1;35704 -1;37626 -1;39136 -1;39461 -1;39903 -1;40032 -1;29752 -1;37282 -1;39145 -1;39470 -1;35707 -1;37627 -1;39910 -1;40042 -1;36163 -1;42075 -1;42125 -1;42197 -1;42127 -1;42203 -1;42260 -1;42320 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10322 B12288.220;25661 B12288.208;27315 B12288.164;27827 B12288.194;29370 B12288.165;27828 B12288.209;29378 B12288.166;31740 B12288.195;31908 B12288.167;29737 B12288.210;37265 B12288.172;35704 B12288.198;37626 B12288.173;39136 B12288.211;39461 B12288.174;39903 B12288.199;40032 B12288.175;29752 B12288.212;37282 B12288.180;39145 B12288.202;39470 B12288.181;35707 B12288.213;37627 B12288.238;39910 B12288.203;40042 B12288.183;36163 B12288.214;42075 B12288.188;42125 B12288.235;42197 B12288.189;42127 B12288.236;42203 B12288.190;42260 B12288.207;42320 B12288.191"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10319 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1734643) 33554432, degreeTerms% "10319 1;10321 -1;26066 -1;28537 -1;27938 -1;29992 -1;32590 -1;32856 -1;33378 -1;34041 -1;29737 -1;37265 -1;35704 -1;37626 -1;39136 -1;39461 -1;39903 -1;40032 -1;33322 -1;40964 -1;41123 -1;41202 -1;41127 -1;41221 -1;41909 -1;41945 -1;36163 -1;42075 -1;42125 -1;42197 -1;42127 -1;42203 -1;42260 -1;42320 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10321 B12288.220;26066 B12288.216;28537 B12288.168;27938 B12288.196;29992 B12288.169;32590 B12288.217;32856 B12288.170;33378 B12288.197;34041 B12288.171;29737 B12288.210;37265 B12288.172;35704 B12288.198;37626 B12288.173;39136 B12288.211;39461 B12288.174;39903 B12288.199;40032 B12288.175;33322 B12288.218;40964 B12288.184;41123 B12288.237;41202 B12288.185;41127 B12288.224;41221 B12288.186;41909 B12288.234;41945 B12288.187;36163 B12288.214;42075 B12288.188;42125 B12288.235;42197 B12288.189;42127 B12288.236;42203 B12288.190;42260 B12288.207;42320 B12288.191"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10319 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2959297) 67108864, degreeTerms% "10319 1;10320 -1;26099 -1;28561 -1;32607 -1;32872 -1;27940 -1;29995 -1;33380 -1;34060 -1;29752 -1;37282 -1;39145 -1;39470 -1;35707 -1;37627 -1;39910 -1;40042 -1;33322 -1;40964 -1;41123 -1;41202 -1;41127 -1;41221 -1;41909 -1;41945 -1;36163 -1;42075 -1;42125 -1;42197 -1;42127 -1;42203 -1;42260 -1;42320 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10320 B12288.220;26099 B12288.225;28561 B12288.176;32607 B12288.200;32872 B12288.177;27940 B12288.223;29995 B12288.227;33380 B12288.201;34060 B12288.179;29752 B12288.212;37282 B12288.180;39145 B12288.202;39470 B12288.181;35707 B12288.213;37627 B12288.238;39910 B12288.203;40042 B12288.183;33322 B12288.218;40964 B12288.184;41123 B12288.237;41202 B12288.185;41127 B12288.224;41221 B12288.186;41909 B12288.234;41945 B12288.187;36163 B12288.214;42075 B12288.188;42125 B12288.235;42197 B12288.189;42127 B12288.236;42203 B12288.190;42260 B12288.207;42320 B12288.191"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10326 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-3476411) 67108864, degreeTerms% "10326 1;10332 -1;18719 -1;20474 -1;20484 -1;21285 -1;27312 -1;29371 -1;29382 -1;31909 -1;28538 -1;29994 -1;32857 -1;34043 -1;37264 -1;37607 -1;39462 -1;40033 -1;28566 -1;32876 -1;30018 -1;34066 -1;37284 -1;39474 -1;37636 -1;40048 -1;40966 -1;41203 -1;41227 -1;41946 -1;42076 -1;42198 -1;42206 -1;42321 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10332 B12288.220;18719 B12288.160;20474 B12288.161;20484 B12288.162;21285 B12288.163;27312 B12288.164;29371 B12288.165;29382 B12288.166;31909 B12288.167;28538 B12288.168;29994 B12288.169;32857 B12288.170;34043 B12288.171;37264 B12288.172;37607 B12288.228;39462 B12288.174;40033 B12288.175;28566 B12288.176;32876 B12288.177;30018 B12288.178;34066 B12288.179;37284 B12288.180;39474 B12288.181;37636 B12288.182;40048 B12288.183;40966 B12288.184;41203 B12288.185;41227 B12288.186;41946 B12288.187;42076 B12288.188;42198 B12288.189;42206 B12288.190;42321 B12288.191"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10326 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2699315) 67108864, degreeTerms% "10326 1;10331 -1;19111 -1;20474 -1;21113 -1;21285 -1;27818 -1;29371 -1;31741 -1;31909 -1;27938 -1;29994 -1;33397 -1;34043 -1;35689 -1;37607 -1;39904 -1;40033 -1;32612 -1;32876 -1;33428 -1;34066 -1;39149 -1;39474 -1;39914 -1;40048 -1;41123 -1;41203 -1;41910 -1;41946 -1;42094 -1;42198 -1;42261 -1;42321 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10331 B12288.220;19111 B12288.192;20474 B12288.161;21113 B12288.193;21285 B12288.163;27818 B12288.194;29371 B12288.165;31741 B12288.195;31909 B12288.167;27938 B12288.229;29994 B12288.169;33397 B12288.197;34043 B12288.171;35689 B12288.198;37607 B12288.228;39904 B12288.199;40033 B12288.175;32612 B12288.200;32876 B12288.177;33428 B12288.201;34066 B12288.179;39149 B12288.202;39474 B12288.181;39914 B12288.203;40048 B12288.183;41123 B12288.239;41203 B12288.185;41910 B12288.221;41946 B12288.187;42094 B12288.206;42198 B12288.189;42261 B12288.207;42321 B12288.191"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1916, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v10326 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-1469867) 33554432, degreeTerms% "10326 1;10330 -1;19138 -1;20484 -1;21113 -1;21285 -1;27859 -1;29382 -1;31741 -1;31909 -1;32591 -1;32857 -1;33397 -1;34043 -1;39137 -1;39462 -1;39904 -1;40033 -1;27963 -1;30018 -1;33428 -1;34066 -1;35718 -1;37636 -1;39914 -1;40048 -1;41132 -1;41227 -1;41910 -1;41946 -1;42122 -1;42206 -1;42261 -1;42321 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "10330 B12288.220;19138 B12288.222;20484 B12288.162;21113 B12288.193;21285 B12288.163;27859 B12288.209;29382 B12288.166;31741 B12288.195;31909 B12288.167;32591 B12288.217;32857 B12288.170;33397 B12288.197;34043 B12288.171;39137 B12288.211;39462 B12288.174;39904 B12288.199;40033 B12288.175;27963 B12288.223;30018 B12288.178;33428 B12288.201;34066 B12288.179;35718 B12288.213;37636 B12288.182;39914 B12288.203;40048 B12288.183;41132 B12288.224;41227 B12288.186;41910 B12288.221;41946 B12288.187;42122 B12288.215;42206 B12288.190;42261 B12288.207;42321 B12288.191"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01916.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12400
end
