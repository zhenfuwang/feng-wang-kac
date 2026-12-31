import FengWangKac.BoltzmannHSEbyRegion

/-! # Uniform gain of the cone-difference exponent after a positive waiting time -/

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

variable {j j₀ : Direction → ℝ}

open scoped Classical
namespace Region

variable (H₀ : Region u ν₀ X δ t τ) (Δ : Plan ν₀)

theorem waited (hs : Separation (Δ.band r) (Δ.split r) (Δ.range r) r)
    (hh : ‖h‖ ≤ r) (h₀ : t ≤ a-Δ.wait r*r^ν₀) (h₁ : a ≤ τ) :
    maximum X (gap r h) u a ≤ exp (-(H₀.base.drag (Δ.band r)*Δ.wait r)) +
      Δ.wait r * H₀.bill Δ r := by
  have hr := hs.positive
  let s := a-Δ.wait r*r^ν₀
  have hk : 0 < Δ.wait r := by unfold Plan.wait; positivity
  have ha : s ≤ a := sub_le_self _ (by positivity)
  have hp := probe_gap hr hh
  have hX := H₀.base.high
  have ht : Icc s a ⊆ Ici 0 := fun _ hz => (H₀.start.trans h₀).trans hz.1
  have hl := (maximum_lip H₀.base.path hp hX).mono ht
  have hb (z) (hz : z ∈ Icc s a) : |maximum X (gap r h) u z| ≤ 1 := by
    have hf := H₀.base.path.density z (ht hz)
    rw [maximum,abs_of_nonneg (height_nn hf hp hX)]
    exact height_unit hf hp hX
  have hi : IntegrableOn (fun _ : ℝ => H₀.bill Δ r) (Ioc s a) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  have he := scaled_bound ha hl hb (H₀.base.drag_pos hs.band)
    (by positivity : 0 < r^ν₀) (le_refl (0:ℝ)) hi
    (ae_of_all _ fun _ => abs_nonneg _) (by simpa only [add_zero] using H₀.slope_ae Δ hs hh h₀ h₁)
  have hm : maximum X (gap r h) u s ≤ 1 :=
    (le_abs_self _).trans (hb s ⟨le_rfl,ha⟩)
  have hv : a-s = Δ.wait r*r^ν₀ := sub_sub_cancel _ _
  rw [zero_div,zero_add,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ha,
    hv,mul_div_cancel_right₀ _ (by positivity : r^ν₀ ≠ 0)] at he
  exact he.trans (add_le_add (mul_le_of_le_one_right (exp_pos _).le hm)
    (le_of_eq (by field_simp)))

include H₀ Δ in
theorem gap_uniform (hs : t < s) (hε : ε ≤ δ+Δ.gain/2) :
    ∃ R > (0:ℝ), ∀ r ∈ Ioc 0 R, ∀ a ∈ Icc s τ, ∀ h : Velocity, ‖h‖ ≤ r →
      maximum X (gap r h) u a ≤ r^(3+ε) := by
  apply mem_nhdsGT_iff_exists_Ioc_subset.mp
  filter_upwards [Δ.separated,(Δ.total_low H₀.base H₀.order.2 hε H₀.M).unit,
    Δ.wait_short hs] with r hp hr he
  intro a ha h hh
  exact (H₀.waited Δ hp hh (he a ha.1) ha.2).trans hr

end Region

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
