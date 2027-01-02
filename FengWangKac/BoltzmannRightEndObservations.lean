import FengWangKac.BoltzmannRightEndShifts

/-! # A right observation test on square-root increments using only coarser dyadic scales -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace RightEnd
open LocalMass.Interior CriticalBand Sharp.Rosenthal CapMass Partial
open MassTime (radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

def Observed (F : (Velocity → ℝ) → ℝ → ℝ → ℝ → Prop)
    (u : ℝ → Velocity → ℝ) (s κ ν : ℝ) : Prop :=
  ∃ τ > (0:ℝ), ∀ c > (0:ℝ), ∃ᶠ n : ℕ in atTop,
    ∃ Y : ℝ → ℝ, (∀ t, 1 ≤ Y t) ∧ Measurable Y ∧
      (∀ᵐ t ∂volume.restrict (Ioc s (s+τ)), ∀ i < n,
        t ≤ s+τ*MassTime.radius i^ν → F (u t) (MassTime.radius i) (κ+ν) (Y t)) ∧
      (∫ t in Ioc s (s+τ), truncate n (κ+ν) Y t) ≤ c*Real.log (n:ℝ)

theorem shifts_small (h : Observed Shifts u s κ ν) (hl : S.Limit φ u)
    (hs : 0 ≤ s) (hν : 0 < ν) (ha : 0 < κ+ν) (ha' : κ+ν < 3) :
    Small u s κ ν := by
  obtain ⟨τ,hτ,h⟩ := h
  obtain ⟨C,hC,hk⟩ := from_shifts ha ha'
  have hc := one_pos.trans_le hC
  refine ⟨τ,hτ,fun c hc' => (h (c/C) (by positivity)).mono ?_⟩
  rintro n ⟨Y,hy,hm,hw,hi⟩
  have hy' := fun t => zero_le_one.trans (hy t)
  have hn := truncate_nn n (κ+ν) hy'
  refine ⟨fun t => C*truncate n (κ+ν) Y t,fun t => mul_nonneg hc.le (hn t),
    (truncate_int n (κ+ν) hy' hm _ _).const_mul _,?_,?_⟩
  · filter_upwards [hw,ae_restrict_mem measurableSet_Ioc] with t ht ht'
    intro i h' ht₀
    have hd := hl.density _ (hs.trans ht'.1.le)
    unfold truncate
    rcases le_total (Y t) (boundAt n (κ+ν)) with hY|hY
    · rw [min_eq_left hY]
      refine hk hd (hy t) (fun k hk => ht k (hk.trans_lt h') (ht₀.trans ?_))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (radius_pos i).le (MassTime.radius_anti hk) hν.le) hτ.le)
    rw [min_eq_right hY]
    exact (unit_bound hd ha.le h'.le).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (boundAt_pos _ _).le hC)
      (Real.rpow_nonneg (radius_pos _).le _))
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hi hc.le).trans_eq ?_
  field_simp

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
