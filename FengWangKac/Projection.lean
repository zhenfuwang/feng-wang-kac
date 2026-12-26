import FengWangKac.Basic
import Mathlib.Tactic.Module

/-!
# Weighted projection in Section 5.2

For the projected vectors of Feng and Wang, take `w i = η (V i)`.
All three maps giving the two coefficients and the residual are linear in
the input vectors. Coincident velocities require care. If every velocity
is the same, the residual is unique but the two coefficients are not.
We choose the scalar coefficient to be zero in this case.
-/

noncomputable section

open scoped InnerProductSpace

namespace FengWangKac

variable {N : ℕ}

/-- Weighted velocity center, also used for the mean of the input vectors. -/
def weightedMean (w : Fin N → ℝ) : Configuration N →ₗ[ℝ] Velocity where
  toFun x := (∑ i, w i)⁻¹ • ∑ i, w i • x i
  map_add' x y := by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_comm (w _) c]
    rw [← Finset.smul_sum, smul_comm]

/-- Removing the center gives the paper's relative velocities. -/
def centered (w : Fin N → ℝ) : Configuration N →ₗ[ℝ] Configuration N where
  toFun x i := x i - weightedMean w x
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, map_add]
    module
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_sub]

theorem centered_apply (w : Fin N → ℝ) (x : Configuration N) (i : Fin N) :
    centered w x i = x i - weightedMean w x := rfl

theorem centered_sum_zero {w : Fin N → ℝ} (hN : 0 < N) (hw : ∀ i, 0 < w i)
    (x : Configuration N) : (∑ i, w i • centered w x i) = 0 := by
  have hs : 0 < ∑ i, w i :=
    Finset.sum_pos (fun i _ => hw i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  simp only [centered_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  change (∑ i, w i • x i) - (∑ i, w i) • ((∑ i, w i)⁻¹ • ∑ i, w i • x i) = 0
  rw [smul_inv_smul₀ hs.ne', sub_self]

/-- Pairing against a fixed family of vectors with weights `w`. -/
def weightedPairing (w : Fin N → ℝ) (x : Configuration N) : Configuration N →ₗ[ℝ] ℝ where
  toFun y := ∑ i, w i * ⟪x i, y i⟫_ℝ
  map_add' y z := by
    simp only [Pi.add_apply, inner_add_right, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [Pi.smul_apply, real_inner_smul_right, RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum, mul_left_comm (w _) c]

theorem weightedPairing_self_eq_zero {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    {x : Configuration N} : weightedPairing w x x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hnn (i : Fin N) (_ : i ∈ Finset.univ) : 0 ≤ w i * ⟪x i, x i⟫_ℝ :=
      mul_nonneg (hw i).le real_inner_self_nonneg
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hx i (Finset.mem_univ i)
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hw i).ne')
  · rintro rfl
    exact map_zero _

/-- Weighted regression coefficient μ. The reciprocal vanishes at zero variance. -/
def projectionSlope (w : Fin N → ℝ) (V : Configuration N) : Configuration N →ₗ[ℝ] ℝ :=
  (weightedPairing w (centered w V) (centered w V))⁻¹ •
    (weightedPairing w (centered w V)).comp (centered w)

/-- The coefficient λ for the constant mode. -/
def projectionShift (w : Fin N → ℝ) (V : Configuration N) : Configuration N →ₗ[ℝ] Velocity where
  toFun p := weightedMean w p - projectionSlope w V p • weightedMean w V
  map_add' p q := by
    simp only [map_add]
    module
  map_smul' c p := by simp only [map_smul, RingHom.id_apply, smul_sub, smul_assoc]

/-- Weighted projection onto the subspace orthogonal to both collision invariants. -/
def projected (w : Fin N → ℝ) (V : Configuration N) : Configuration N →ₗ[ℝ] Configuration N where
  toFun p := centered w p - projectionSlope w V p • centered w V
  map_add' p q := by
    simp only [map_add]
    module
  map_smul' c p := by simp only [map_smul, RingHom.id_apply, smul_sub, smul_assoc]

theorem projected_apply (w : Fin N → ℝ) (V p : Configuration N) (i : Fin N) :
    projected w V p i = p i - projectionShift w V p - projectionSlope w V p • V i := by
  change p i - weightedMean w p - projectionSlope w V p • (V i - weightedMean w V) =
    p i - (weightedMean w p - projectionSlope w V p • weightedMean w V) -
      projectionSlope w V p • V i
  module

theorem projected_sum_zero {w : Fin N → ℝ} (hN : 0 < N) (hw : ∀ i, 0 < w i)
    (V p : Configuration N) : (∑ i, w i • projected w V p i) = 0 := by
  change (∑ i, w i • (centered w p i - projectionSlope w V p • centered w V i)) = 0
  simp only [smul_sub, Finset.sum_sub_distrib, smul_comm (w _) (projectionSlope w V p),
    ← Finset.smul_sum, centered_sum_zero hN hw, smul_zero, sub_self]

theorem projected_orthogonal_centered {w : Fin N → ℝ} (hw : ∀ i, 0 < w i)
    (V p : Configuration N) :
    weightedPairing w (centered w V) (projected w V p) = 0 := by
  let x := centered w V
  change weightedPairing w x (centered w p - projectionSlope w V p • x) = 0
  rw [map_sub, map_smul, smul_eq_mul]
  change weightedPairing w x (centered w p) -
    ((weightedPairing w x x)⁻¹ * weightedPairing w x (centered w p)) * weightedPairing w x x = 0
  by_cases h : weightedPairing w x x = 0
  · have hx := (weightedPairing_self_eq_zero hw).mp h
    simp [hx, weightedPairing]
  · rw [mul_comm _ (weightedPairing w x x), mul_inv_cancel_left₀ h, sub_self]

theorem weightedPairing_affine (w : Fin N → ℝ) (V q : Configuration N) (a : Velocity) (c : ℝ) :
    weightedPairing w (fun i => a + c • V i) q =
      ⟪a, ∑ i, w i • q i⟫_ℝ + c * weightedPairing w V q := by
  simp only [weightedPairing, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left,
    real_inner_smul_left, mul_add, Finset.sum_add_distrib, inner_sum, real_inner_smul_right,
    Finset.mul_sum, mul_left_comm (w _) c]

/-- The uncentered orthogonality relation as stated in Section 5.2. -/
theorem projected_orthogonal {w : Fin N → ℝ} (hN : 0 < N) (hw : ∀ i, 0 < w i)
    (V p : Configuration N) : (∑ i, w i * ⟪V i, projected w V p i⟫_ℝ) = 0 := by
  have he : centered w V = fun i => -weightedMean w V + (1 : ℝ) • V i := by
    funext i
    rw [centered_apply, one_smul, add_comm, sub_eq_add_neg]
  have h := projected_orthogonal_centered hw V p
  rw [he, weightedPairing_affine, projected_sum_zero hN hw, inner_zero_right,
    zero_add, one_mul] at h
  exact h

/-- Simultaneous centering of the velocities and projection of the input vectors.
No assumption about the rank of the velocity covariance is required. -/
theorem exists_projection {w : Fin N → ℝ} (hN : 0 < N) (hw : ∀ i, 0 < w i)
    (V p : Configuration N) :
    ∃ (b a : Velocity) (c : ℝ), (∑ i, w i • (V i - b)) = 0 ∧
      (∑ i, w i • (p i - a - c • V i)) = 0 ∧
      (∑ i, w i * ⟪V i - b, p i - a - c • V i⟫_ℝ) = 0 := by
  refine ⟨weightedMean w V, projectionShift w V p, projectionSlope w V p,
    centered_sum_zero hN hw V, ?_, ?_⟩
  · simp only [← projected_apply]
    exact projected_sum_zero hN hw V p
  · simp only [← projected_apply]
    exact projected_orthogonal_centered hw V p

/-- Any coefficients satisfying the two orthogonality conditions yield the
same projected vectors, including when all velocities coincide. -/
theorem projected_unique {w : Fin N → ℝ} (hN : 0 < N) (hw : ∀ i, 0 < w i)
    {V p : Configuration N} {a : Velocity} {c : ℝ}
    (hz : (∑ i, w i • (p i - a - c • V i)) = 0)
    (ho : (∑ i, w i * ⟪V i, p i - a - c • V i⟫_ℝ) = 0) :
    (fun i => p i - a - c • V i) = projected w V p := by
  let q : Configuration N := fun i => p i - a - c • V i
  let u := q - projected w V p
  have hsum : (∑ i, w i • u i) = 0 := by
    simp only [u, q, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib,
      projected_sum_zero hN hw, sub_zero]
    simpa only [smul_sub, Finset.sum_sub_distrib] using hz
  have horth : weightedPairing w V u = 0 := by
    have hq : weightedPairing w V q = 0 := ho
    have hp : weightedPairing w V (projected w V p) = 0 := projected_orthogonal hN hw V p
    rw [show u = q - projected w V p from rfl, map_sub, hq, hp, sub_self]
  have ha : u = fun i => (projectionShift w V p - a) + (projectionSlope w V p - c) • V i := by
    funext i
    simp only [u, q, Pi.sub_apply, projected_apply]
    module
  have hu : weightedPairing w u u = 0 := by
    calc
      _ = weightedPairing w
          (fun i => (projectionShift w V p - a) + (projectionSlope w V p - c) • V i) u :=
        congrArg (fun x => weightedPairing w x u) ha
      _ = 0 := by rw [weightedPairing_affine, hsum, horth, inner_zero_right, mul_zero, zero_add]
  exact sub_eq_zero.mp ((weightedPairing_self_eq_zero hw).mp hu)

/-- For nonconstant configurations the coefficients of the removed affine field
are unique too. -/
theorem projection_coefficients_unique {V p : Configuration N} {i j : Fin N}
    (hij : V i ≠ V j) {a a' : Velocity} {c c' : ℝ}
    (he : (fun k => p k - a - c • V k) = fun k => p k - a' - c' • V k) :
    a = a' ∧ c = c' := by
  have h (k : Fin N) : (c - c') • V k = a' - a := by
    have hk : p k - a - c • V k = p k - a' - c' • V k := congrFun he k
    rw [sub_sub, sub_sub, sub_right_inj] at hk
    rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm _ a, hk]
  have hz : (c - c') • (V i - V j) = 0 := by rw [smul_sub, h i, h j, sub_self]
  have hc := (smul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hij)
  have ha := h i
  rw [hc, zero_smul] at ha
  exact ⟨(sub_eq_zero.mp ha.symm).symm, sub_eq_zero.mp hc⟩

/-- For a constant configuration there is a one-parameter ambiguity in the
coefficients, even though the residual is independent of the chosen pair. -/
theorem projection_constant (v a : Velocity) (c d : ℝ) (p : Configuration N) :
    (fun i => p i - (a - d • v) - (c + d) • v) = fun i => p i - a - c • v := by
  funext i
  module

end FengWangKac
