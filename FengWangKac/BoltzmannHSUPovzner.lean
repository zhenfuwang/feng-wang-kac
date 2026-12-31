import FengWangKac.BoltzmannHSUWeights

/-! # Uniform gain suppression for the hard-sphere exponential moment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSU
open HardRelaxation

variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {C c a A B E T t s x y z d δ ε K D L M R r η : ℝ} {n : ℕ}
variable {v w : Velocity} {p : Pair} {σ e : Direction}

theorem load_pair (n : ℕ) (ha : 0 ≤ a) (p : Pair) :
    poly n (a * energy p) ≤ load n a p.1 * load n a p.2 := by
  rw [energy,mul_add]
  exact poly_mul n (by positivity) (by positivity)

theorem load_out (n : ℕ) (ha : 0 ≤ a) (p : Pair) (σ : Direction) :
    load n a (outgoing p σ).1 ≤ poly n (a*energy p) := by
  rw [← energy_outgoing p σ,energy]
  exact poly_mono n (by positivity) (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg _)) ha)

theorem load_direction (n : ℕ) (ha : 0 ≤ a) (p : Pair) :
    Integrable (fun σ => load n a (outgoing p σ).1) surface := by
  have hm : Measurable (fun σ => load n a (outgoing p σ).1) := ((load_meas n a).comp (continuous_fst.measurable.comp
    (continuous_outgoing.measurable.comp (measurable_const.prodMk measurable_id))))
  refine (integrable_const (poly n (a*energy p))).mono' hm.aestronglyMeasurable ?_
  filter_upwards with σ
  rw [Real.norm_of_nonneg (load_pos _ ha _).le]
  exact load_out n ha _ _

theorem load_angular :
    ∃ K > (0:ℝ), ∀ n : ℕ, K ≤ n → ∀ a ≥ (0:ℝ), ∀ p : Pair,
      (∫ σ, load n a (outgoing p σ).1 ∂surface) ≤
        4*π*(exp K + load n a p.1 * load n a p.2 / 16) := by
  obtain ⟨δ,hδ,hcap⟩ := tiny_caps (show 0 < 4*π/32 by positivity)
  have hd := hδ.1
  let K := 128 / δ
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,fun n hn a ha p => ?_⟩
  let H := load n a p.1 * load n a p.2
  have hH : 0 < H := mul_pos (load_pos _ ha _) (load_pos _ ha _)
  have hp (σ : Direction) : load n a (outgoing p σ).1 ≤
      (exp K + H/32) + H * rim δ (dot (bisector p) σ) := by
    have hx := (rim_bound δ (dot (bisector p) σ)).1
    have hy := load_out n ha p σ
    have hz := load_pair n ha p
    rcases le_or_gt (a * energy p) K with hlow|hhigh
    · have h₁ := ((hy.trans (poly_exp _ (mul_nonneg ha (energy_nonneg _)))).trans
        (exp_le_exp.mpr hlow))
      exact h₁.trans ((le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (mul_nonneg hH.le hx)))
    by_cases hr : 1-δ ≤ dot (bisector p) σ
    · rw [rim,if_pos hr,mul_one]
      exact (hy.trans hz).trans (le_add_of_nonneg_left (by positivity))
    have hsmall := poly_small hn hK (d := δ/2) ⟨half_pos hd,by linarith [hδ.2]⟩ hhigh.le
      (show 0 ≤ a*‖(outgoing p σ).1‖^2 by positivity) (by
      have hh := mul_le_mul_of_nonneg_left (outside_cap p σ hδ.2 (not_le.mp hr)) ha
      linarith only [hh])
    have hscale : δ / 2 * K / 2 = 32 := by unfold K; field_simp; ring
    rw [hscale] at hsmall
    have h₁ : load n a (outgoing p σ).1 ≤ H/32 := (le_div_iff₀ (by norm_num)).mpr
      (hsmall.trans hz)
    exact h₁.trans ((le_add_of_nonneg_left (exp_pos _).le).trans
      (le_add_of_nonneg_right (mul_nonneg hH.le hx)))
  have hi := (rim_int δ (bisector p)).const_mul H
  refine (integral_mono (load_direction n ha p)
    ((integrable_const _).add'' hi) hp).trans ?_
  rw [integral_add (integrable_const _) hi, integral_const, surface_mass, smul_eq_mul,
    integral_const_mul]
  change _ ≤ 4*π*(exp K + H/16)
  linarith only [mul_le_mul_of_nonneg_left (hcap (bisector p)) hH.le]

end FengWangKac.Boltzmann.HSU
