import FengWangKac.BoltzmannHSEhPhi

/-! # Affine support and maximizing coefficients for the clipped Hessian power -/

noncomputable section
open Real Set
open scoped InnerProductSpace

namespace FengWangKac.Boltzmann.Fisher.Hessian

variable {p t a b : ℝ}
variable {H K : Hess} {e : Axes} {q : coeff}

def slope (p : ℝ) (e : Axes) (q : coeff) (H : Hess) :=
  ∑ i, p * q i ^ (p - 1) * H (e i) (e i)

def value (p : ℝ) (e : Axes) (q : coeff) (H : Hess) :=
  ∑ i, term p (q i) (H (e i) (e i))

theorem value_le_score (hp : 1 < p) (e : Axes) (hq : ∀ i, 0 ≤ q i) (H : Hess) :
    value p e q H ≤ score p H e :=
  Finset.sum_le_sum fun i _ => term_le hp (hq i) _

theorem value_le_phi (hp : 1 < p) (he : Orthonormal ℝ e) (hq : ∀ i, 0 ≤ q i) (H : Hess) :
    value p e q H ≤ phi p H :=
  (value_le_score hp e hq H).trans (score_le_phi (zero_le_one.trans hp.le) H he)

theorem value_clip (hp : 1 < p) (e : Axes) (H : Hess) :
    value p e (clip H e) H = score p H e :=
  Finset.sum_congr rfl fun _ _ => term_max hp _

theorem value_sub (p : ℝ) (e : Axes) (q : coeff) (K H : Hess) :
    value p e q K - value p e q H = slope p e q (K-H) := by
  unfold value slope
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [term, ContinuousLinearMap.sub_apply]
  ring

/-- Maximizing data, normalized by taking zero on all nonpositive diagonal entries. -/
structure Maximizer (p : ℝ) (H : Hess) (e : Axes) (q : coeff) : Prop where
  ortho : Orthonormal ℝ e
  clipped : q = clip H e
  eq : value p e q H = phi p H

theorem exists_maximizer (hp : 1 < p) (H : Hess) :
    ∃ (e : Axes) (q : coeff), Maximizer p H e q := by
  obtain ⟨e,he,hmax⟩ := exists_score_eq (zero_le_one.trans hp.le) H
  exact ⟨e,clip H e,he,rfl,(value_clip hp e H).trans hmax⟩

theorem Maximizer.nonneg (h : Maximizer p H e q) (i : Fin 3) : 0 ≤ q i :=
  h.clipped.symm ▸ clip_nonneg H e i

theorem Maximizer.le_norm (h : Maximizer p H e q) (i : Fin 3) : q i ≤ ‖H‖ :=
  h.clipped.symm ▸ clip_le h.ortho H i

theorem Maximizer.support (h : Maximizer p H e q) (hp : 1 < p) (K : Hess) :
    phi p H + slope p e q (K-H) ≤ phi p K := by
  rw [← value_sub, ← h.eq, add_sub_cancel]
  exact value_le_phi hp h.ortho h.nonneg K

end FengWangKac.Boltzmann.Fisher.Hessian
