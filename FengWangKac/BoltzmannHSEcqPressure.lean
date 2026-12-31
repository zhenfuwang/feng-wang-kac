import FengWangKac.BoltzmannHSEcqScale

/-! # Comparing truncated potentials at two times via localized cap transfers -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open CapMass
namespace Kato

variable {j k N : ℕ} {d₀' K₀ K₁ R₁ ξ₁ : ℝ}
open Interior
theorem cut_change (hf : Density f) (hk : 0 < κ) (hr : 0 < r) (y v : Velocity) :
    Interior.cut f y κ r v - Interior.cut f y κ (2*r) v ≤
      2*r^(-κ)*(CapMass.cap (4*r) (v-y)*f v) := by
  rcases le_total (2*r) ‖v-y‖ with hv|hv
  · rw [Interior.cut,Interior.cut,max_eq_right (show r ≤ ‖v-y‖ by linarith),
      max_eq_right hv,sub_self]
    exact mul_nonneg (by positivity) (mul_nonneg (cap_mem _ _).1 (hf.nonneg _))
  have hh : 1 ≤ 2*CapMass.cap (4*r) (v-y) := by
    rw [cap_inside (by positivity) (by linarith : ‖v-y‖ ≤ 4*r)]
    field_simp
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hv 2]
  refine (sub_le_self _ (cut_nn hf y κ (2*r) v)).trans
    ((cut_inside hf hk hr (le_max_left _ _)).trans ?_)
  exact (le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg hr.le _) (hf.nonneg _))
    hh).trans_eq (by ring)

theorem pressure_step (hf : Density f) (hg : Density g) (hr : 0 < r)
    (hk : 2 ≤ κ) (hu : κ ≤ 3) (hn : 3 ≤ n) (y : Velocity)
    (ht : shadow n (4*r) y f ≤ 2 * shadow n (4*r) y g) :
    pressure f r κ y - pressure f (2*r) κ y ≤
      8 * 48^n * (softened g r κ y - softened g (2*r) κ y) := by
  have hk' : 0 < κ := by linarith
  have hr' : 0 < 4*r := by positivity
  have hi := (cut_int hf hk' hr y).sub (cut_int hf hk' (show 0 < 2*r by positivity) y)
  have hh := integral_mono hi (((probe_cap hr').int hf y).const_mul (2*r^(-κ)))
    (cut_change hf hk' hr y)
  simp only [Pi.sub_apply] at hh
  rw [integral_sub (cut_int hf hk' hr y) (cut_int hf hk' (show 0 < 2*r by positivity) y),integral_const_mul] at hh
  have h₁ := mul_le_mul_of_nonneg_left
    ((cap_bound hf hr' (show 1 ≤ n by omega) y).trans ht)
    (show 0 ≤ 2*r^(-κ) by positivity)
  refine hh.trans (h₁.trans ?_)
  linarith only [scale_charge hg hr hk hu hn y]

theorem pressure_large (hf : Density f) (hr : 1 ≤ r) (hk : 0 < κ) (y : Velocity) :
    pressure f r κ y ≤ 1 := by
  have hh := integral_mono (cut_int hf hk (zero_lt_one.trans_le hr) y) hf.integrable
    fun v => (cut_inside hf hk zero_lt_one (hr.trans (le_max_left _ _))).trans_eq
      (by rw [Real.one_rpow,one_mul])
  exact hh.trans_eq hf.mass

theorem compare (hf : Density f) (hg : Density g) (ha : 0 < a)
    (hk : 2 ≤ κ) (hu : κ ≤ 3) (hn : 3 ≤ n) (y : Velocity)
    (ht : ∀ r ≥ a, shadow n r y f ≤ 2 * shadow n r y g) :
    pressure f a κ y ≤ 1 + 8 * 48^n * pressure g a κ y := by
  have hk' : 0 < κ := by linarith
  have h : ∀ m : ℕ, ∀ r ≥ a, 1 ≤ 2^m*r →
      pressure f r κ y ≤ 1 + 8 * 48^n * softened g r κ y := by
    intro m
    induction m with
    | zero =>
      intro r hr h₁
      rw [pow_zero,one_mul] at h₁
      have hh : 0 ≤ softened g r κ y := integral_nonneg (soft_nn hg (ha.trans_le hr) κ y)
      exact (pressure_large hf h₁ hk' y).trans (le_add_of_nonneg_right (by positivity))
    | succ m ih =>
      intro r hr h₁
      rw [pow_succ,mul_assoc] at h₁
      have h₂ := ih (2*r) (by linarith) h₁
      have h₃ := pressure_step hf hg (ha.trans_le hr) hk hu hn y (ht _ (by linarith))
      linarith only [h₂,h₃]
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/a) (by norm_num : (1:ℝ) < 2)
  refine (h m a le_rfl ((div_le_iff₀ ha).mp hm.le)).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left
    (integral_mono (soft_int hg ha hk' y) (cut_int hg hk' ha y) (soft_le hg ha hk' y))
    (by positivity)

end Kato
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
