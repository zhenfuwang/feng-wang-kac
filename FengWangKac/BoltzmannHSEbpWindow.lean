import FengWangKac.BoltzmannHSEboMinor

/-! # Power-law mass of an angular interval away from grazing -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap
def window (b : Angular) (s t : ℝ) (e : Direction) (σ : Direction) :=
  if bend e σ ∈ Ioc s t then b (dot e σ) else 0

theorem window_mem (b : Angular) (s t : ℝ) (e σ : Direction) :
    window b s t e σ ∈ Icc 0 (wide b e s σ) := by
  by_cases h : bend e σ ∈ Ioc s t
  · rw [window,if_pos h,wide,if_pos h.1]
    exact ⟨b.nonneg _,le_rfl⟩
  rw [window,if_neg h]
  exact ⟨le_rfl,wide_nn _ _ _ _⟩

theorem window_meas (b : Angular) (s t : ℝ) (e : Direction) :
    Measurable (window b s t e) :=
  Measurable.ite ((bend_meas e) measurableSet_Ioc)
    (b.measurable.comp (measurable_dot e)) measurable_const

theorem window_eq (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 < s) (hu : t ≤ 1) (e : Direction) :
    (∫ σ, window b s t e σ ∂surface) = ∫ a in Ioc s t, β a := by
  let E := Ioc s t
  have he : E ⊆ Ioc 0 (π/2) := Ioc_subset_Ioc hs.le (by linarith [two_le_pi])
  let q := E.indicator (fun _ => (1:ℝ))
  have hq : Measurable q := measurable_const.indicator measurableSet_Ioc
  refine Eq.trans ?_ ((bend_formula hb e hq).trans ?_)
  · apply integral_congr_ae
    filter_upwards with σ
    by_cases h : bend e σ ∈ E
    · rw [window,if_pos h,show q (bend e σ) = 1 from indicator_of_mem h _,mul_one]
    rw [window,if_neg h,show q (bend e σ) = 0 from indicator_of_notMem h _,mul_zero]
  have hh : (fun a => β a*q a) = E.indicator β := by
    funext a
    by_cases h : a ∈ E <;> simp [q,h]
  rw [hh,integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset he]

theorem window_expected (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hr : 0 < R) (hs : R ≤ s) (ht : s ≤ t) (hu : t ≤ 1)
    (hw : t-s ≤ C*R) (e : Direction) :
    Expected surface (window b s t e) (D*C*R^(-ν₀)) := by
  have hs' := hr.trans_le hs
  have hi := (hg.long e hs').mono (window_meas b s t e)
    (fun σ => (window_mem _ _ _ _ σ).1) (fun σ => (window_mem _ _ _ _ σ).2)
  refine ⟨hi.integrable,?_⟩
  rw [window_eq hb hs' hu e]
  let m := D*R^(-1-ν₀)
  have hD := hb.upper_pos
  have hv := hb.exponent.1
  have hm : 0 ≤ m := by unfold m; positivity
  have he : Ioc s t ⊆ Ioc 0 (π/2) := Ioc_subset_Ioc hs'.le (by linarith [two_le_pi])
  have h₀ : IntegrableOn (fun _ => m) (Ioc s t) := integrableOn_const measure_Ioc_lt_top.ne
  have h₁ : ∀ a ∈ Ioc s t, ‖β a‖ ≤ m := by
    intro a ha
    have hz := (mul_pos hb.lower_pos (Real.rpow_pos_of_pos (he ha).1 _)).trans_le (hb.lower _ (he ha))
    rw [Real.norm_of_nonneg hz.le]
    exact (hb.upper _ (he ha)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr (hs.trans ha.1.le) (by linarith)) hD.le)
  have h₂ : IntegrableOn β (Ioc s t) := h₀.mono' hb.measurable.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono h₁)
  refine (setIntegral_mono_on h₂ h₀ measurableSet_Ioc
    (fun a ha => (le_abs_self _).trans (h₁ a ha))).trans ?_
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ht]
  refine (mul_le_mul_of_nonneg_right hw hm).trans_eq ?_
  unfold m
  rw [sub_eq_add_neg (-1:ℝ),Real.rpow_add hr,Real.rpow_neg_one]
  field_simp

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
