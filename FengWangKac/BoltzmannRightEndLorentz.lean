import FengWangKac.BoltzmannRightEndLevelCriterion

/-! # An unweighted weak velocity norm at the loss exponent, on right time windows -/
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

theorem local_volume (hf : Density f) (hM : 0 < M) (x : Velocity) (r : ℝ) :
    volume.real (closedBall x r ∩ {v | M < f v}) ≤ volume.real {v | M < f v} := by
  have hi := Superlevel.gate_int hf hM
  have he : Superlevel.gate M f = {v | M < f v}.indicator (fun _ => (1:ℝ)) := by
    ext v
    simp only [Superlevel.gate,Set.indicator,mem_setOf_eq]
  rw [he] at hi
  have h := setIntegral_le_integral hi (ae_of_all _ (fun v =>
    indicator_nonneg (fun _ _ => zero_le_one) v)) (s := closedBall x r)
  have hm : MeasurableSet {v | M < f v} := measurableSet_lt measurable_const hf.measurable
  rwa [setIntegral_indicator hm,integral_indicator hm,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one] at h

def High (f : Velocity → ℝ) (P Y : ℝ) : Prop :=
  ∀ M ≥ Y, M^P*volume.real {v | M < f v} ≤ Y^P

theorem High.levels (h : High f P Y) (hf : Density f) (hy : 0 < Y)
    (ha : α < 3) (he : P = 3/(3-α)) (hr : r ∈ Ioc (0:ℝ) 1) :
    Levels f r α P Y := by
  have hh : 3+(α-3)*P = 0 := by
    have h' := sub_pos.mpr ha
    rw [he]
    field_simp
    ring
  intro x M hM
  rw [hh,Real.rpow_zero,mul_one]
  have h₁ := (le_mul_of_one_le_right hy.le
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2 (sub_nonpos.mpr ha.le))).trans hM
  exact (mul_le_mul_of_nonneg_left (local_volume hf (hy.trans_le h₁) x r)
    (Real.rpow_nonneg (hy.le.trans h₁) _)).trans (h M h₁)

def Lorentz (u : ℝ → Velocity → ℝ) (s α : ℝ) : Prop :=
  ∃ τ > (0:ℝ), ∃ Y : ℝ → ℝ, (∀ t, 0 < Y t) ∧ Measurable Y ∧
    (∀ᵐ t ∂volume.restrict (Ioc s (s+τ)), High (u t) (3/(3-α)) (Y t)) ∧
    ∀ c > (0:ℝ), ∃ᶠ n : ℕ in atTop,
      (∫ t in Ioc s (s+τ), truncate n α Y t) ≤ c*Real.log (n:ℝ)

theorem Lorentz.truncated (h : Lorentz u s (κ+ν)) (hl : S.Limit φ u)
    (hs : 0 ≤ s) (ha : κ+ν < 3) : Truncated u s κ ν (3/(3-(κ+ν))) := by
  obtain ⟨τ,hτ,Y,hy,hm,hw,hi⟩ := h
  refine ⟨τ,hτ,fun c hc => (hi c hc).mono fun n hn => ⟨Y,hy,hm,?_,hn⟩⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,hw] with t ht hh
  exact fun i _ _ => hh.levels (hl.density _ (hs.trans ht.1.le)) (hy t) ha rfl
    ⟨radius_pos i,radius_one i⟩

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
