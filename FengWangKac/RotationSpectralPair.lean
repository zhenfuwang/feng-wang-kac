import FengWangKac.RotationCalculus

/-!
# The weighted bilinear forms for angular derivatives

All functions are integrated against a nonnegative compactly supported
weight. Orthogonality follows from symmetry of the angular Dirichlet
form. The zero eigenvalue is handled without assuming a positive weight.
-/

noncomputable section
open MeasureTheory Finset
open scoped ContDiff

namespace FengWangKac.Rotation.Spectral

def pair (ρ f g : Velocity → ℝ) := avg ρ (fun x => f x * g x)

def energy (ρ f g : Velocity → ℝ) := ∑ i, pair ρ (X i f) (X i g)

variable {ρ f g : Velocity → ℝ} {a b : ℝ}

theorem pair_comm (ρ f g : Velocity → ℝ) : pair ρ f g = pair ρ g f := by
  unfold pair
  simp_rw [mul_comm (f _) (g _)]

theorem energy_comm (ρ f g : Velocity → ℝ) : energy ρ f g = energy ρ g f :=
  sum_congr rfl fun _ _ => pair_comm _ _ _

theorem nonneg (h : Weight ρ) (f : Velocity → ℝ) : 0 ≤ pair ρ f f :=
  integral_nonneg fun x => mul_nonneg (h.nonneg x) (mul_self_nonneg _)

theorem integrable (h : Weight ρ) (hf : Continuous f) :
    Integrable (fun x => ρ x * f x) :=
  (h.smooth.continuous.mul hf).integrable_of_hasCompactSupport h.compact.mul_right

theorem sub_square (h : Weight ρ) (hf : Continuous f) (hg : Continuous g) :
    pair ρ (fun x => f x - g x) (fun x => f x - g x) =
      pair ρ f f - 2 * pair ρ f g + pair ρ g g := by
  have he (x : Velocity) : ρ x * ((f x - g x) * (f x - g x)) =
      ρ x * (f x * f x) - 2 * (ρ x * (f x * g x)) + ρ x * (g x * g x) := by ring
  have hi := integrable h (hf.mul hf)
  have hj := (integrable h (hf.mul hg)).const_mul (2:ℝ)
  have hk := integrable h (hg.mul hg)
  unfold pair avg
  simp_rw [he]
  rw [integral_add (hi.sub' hj) hk,integral_sub hi hj,integral_const_mul]

theorem pair_sum {ι : Type} (h : Weight ρ) (hf : Continuous f)
    {s : Finset ι} {q : ι → Velocity → ℝ}
    (hq : ∀ i ∈ s, Continuous (q i)) (t : ι → ℝ) :
    pair ρ f (fun x => ∑ i ∈ s, t i * q i x) = ∑ i ∈ s, t i * pair ρ f (q i) := by
  have he (x : Velocity) : ρ x * (f x * ∑ i ∈ s, t i * q i x) =
      ∑ i ∈ s, t i * (ρ x * (f x * q i x)) := by
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  unfold pair avg
  simp_rw [he]
  rw [integral_finset_sum _ (fun i hi => (integrable h (hf.mul (hq i hi))).const_mul (t i))]
  exact sum_congr rfl fun i _ => integral_const_mul _ _

theorem pair_sum_one {ι : Type} (h : Weight ρ) (hf : Continuous f)
    {s : Finset ι} {q : ι → Velocity → ℝ} (hq : ∀ i ∈ s, Continuous (q i)) :
    pair ρ f (fun x => ∑ i ∈ s, q i x) = ∑ i ∈ s, pair ρ f (q i) := by
  simpa only [one_mul] using pair_sum h hf hq (fun _ => 1)

theorem eigen (h : Weight ρ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ x, lap g x = -a * g x) : energy ρ f g = a * pair ρ f g := by
  have hx : energy ρ f g = -(pair ρ f (lap g)) := by
    have hs (i : Fin 3) (_ : i ∈ univ) := (X_smooth i (X_smooth i hg)).continuous
    unfold energy lap
    rw [pair_sum_one h hf.continuous hs,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => h.ibp i hf (X_smooth i hg)
  have hy (x : Velocity) : ρ x * (f x * lap g x) = -a * (ρ x * (f x * g x)) := by
    rw [he]; ring
  rw [hx]
  unfold pair avg
  simp_rw [hy]
  rw [integral_const_mul,neg_mul,neg_neg]

theorem orthogonal (h : Weight ρ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ha : ∀ x, lap f x = -a * f x) (hb : ∀ x, lap g x = -b * g x)
    (hne : a ≠ b) : pair ρ f g = 0 := by
  have he := energy_comm ρ f g
  rw [eigen h hf hg hb,eigen h hg hf ha,pair_comm ρ g f] at he
  exact (mul_eq_zero.mp (show (a-b) * pair ρ f g = 0 by rw [sub_mul,he,sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

theorem zero_mode (h : Weight ρ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (he : ∀ x, lap g x = -(0:ℝ) * g x) (j : Fin 3) : pair ρ (X j f) g = 0 := by
  have hz := eigen h hg hg he
  rw [zero_mul] at hz
  have hi : pair ρ (X j g) (X j g) = 0 :=
    le_antisymm ((single_le_sum (f := fun i => pair ρ (X i g) (X i g))
      (fun i _ => nonneg h _) (mem_univ j)).trans_eq hz) (nonneg h _)
  have hc := (X_smooth j hg).continuous
  have hu := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (h.nonneg x) (mul_self_nonneg _)) (integrable h (hc.mul hc))).mp hi
  change avg ρ (fun x => X j f x * g x) = 0
  rw [h.ibp j hf hg,neg_eq_zero]
  unfold avg
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hu] with x hx
  change ρ x * (X j g x * X j g x) = 0 at hx
  rcases mul_eq_zero.mp hx with hx|hx
  · simp [hx]
  · simp [mul_self_eq_zero.mp hx]

end FengWangKac.Rotation.Spectral
