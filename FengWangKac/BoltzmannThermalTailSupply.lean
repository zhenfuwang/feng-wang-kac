import FengWangKac.BoltzmannThermalTailStep
import FengWangKac.BoltzmannHSLkUniform

/-! # Moment and potential control from a cubic ceiling on the classical interval -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.ThermalTail
open HighTail (index index_mem)
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}

theorem ControlOn.iterate (h : ControlOn b u γ ν₀ l T R B K P X V₀ n)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (i : ℕ) :
    ∀ M > (0:ℝ), M ≤ 2^i → Step u γ 0 T P X K M := by
  induction i with
  | zero => simpa only [pow_zero] using (fun M hM => h.base hl (M := M) hM)
  | succ i ih =>
    intro M hM hu
    rw [pow_succ] at hu
    exact h.step hl hb hM (ih _ (half_pos hM) ((div_le_iff₀ zero_lt_two).mpr hu))

theorem ControlOn.propagate (h : ControlOn b u γ ν₀ l T R B K P X V₀ n)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (ht : t ∈ Icc 0 T) :
    Decay (u t) P X := by
  intro M hM
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt M (by norm_num : (1:ℝ) < 2)
  exact (h.iterate hl hb i M hM hi.le t ht).1

theorem weighted (hf : LogSlice f c C a A L) (he : g =ᵐ[volume] f)
    (h : moment n f ≤ B) (hn : 0 < n) :
    Expected volume (Relaxation.weight n g) B := by
  have h₁ : Relaxation.weight n g =ᵐ[volume] Relaxation.weight n f := by
    filter_upwards [he] with v hv
    rw [Relaxation.weight,Relaxation.weight,hv]
  exact ⟨(weight_int hf hn).congr h₁.symm,(integral_congr_ae h₁).trans_le h⟩

theorem control (hl : S.Limit φ u) (hu : LogSolution b γ u₀ T c C a A L) (he : u₀ 0 = f) (ht : t ∈ Icc 0 T) (hR : 0 < R)
    (h₂ : moment 2 (u₀ t) ≤ B) (h₃ : (∫ v, u₀ t v ^ 3) ≤ Y) (hr : 4*(B+Y) ≤ R^2) :
    ∃ Z, Control (u t) γ R Z := by
  have h := hu.slice _ ht
  have hf := hl.density _ ht.1
  have hq := hl.agreement hu he ht
  have hj : -γ < 3 := by linarith only [S.soft.1]
  have hc := h.bounds.upper_pos
  have hd : ∀ᵐ v, u t v ≤ C := hq.mono fun v hv =>
    hv.trans_le ((h.bounds.upper v).trans (bell_cap hc.le h.bounds.decay.le v))
  have hg : (∫ v, u t v ^ 3) = ∫ v, u₀ t v ^ 3 := by
    apply integral_congr_ae
    filter_upwards [hq] with v hv
    rw [hv]
  refine ⟨_,hf,S.soft,hR,(CapMass.budget_pos (le_max_right (π*4/3*C) 1) hj).le,?_,
    _,_,weighted h hq h₂ (by decide),⟨(hl.cubic ht.1).integrable,hg.trans_le h₃⟩,hr⟩
  exact Superlevel.loss_bound hf S.soft hj (CapMass.of_bounded hf hd hc.le le_rfl)

end BalanceTail.ThermalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
