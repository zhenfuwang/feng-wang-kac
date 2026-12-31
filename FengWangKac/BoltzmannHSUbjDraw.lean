import FengWangKac.BoltzmannHSUbjArc

/-! # Transfer through a smooth comparison density with no cost on the rough partner -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}

def FarTurns (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (ρ B : ℝ) :=
  ∀ w : Velocity, ∃ G : ℝ → ℝ, Expected (angleMeasure b) G B ∧
    ∀ᵐ s ∂angleMeasure b, Expected (spinLaw γ) (rimBend ρ f w s) (G s)

def farError (γ ρ : ℝ) := 2*(ρ/2)^γ + ρ^γ

theorem bend_charge (hg : LogSlice g c C a A L) (hf : Density f)
    (hγ : VerySoft γ) (hρ : 0 < ρ) (hs : FoldAngle s)
    (ht : Expected (spinLaw γ) (rimBend ρ f w s) B) :
    Expected (spinLaw γ) (bend g w s)
      (B + (4*(ρ^(γ+3)*slopePrice g w)*s + farError γ ρ * velocityL1 f g)) := by
  have hn := lowBend_bound hg hγ hs (lowSlope_pre hg hγ hρ w)
  have hj := rimBend_compare hf (density_slice hg) hγ hρ hs ht
  refine ((hj.add hn).mono (bend_meas hg.continuous.measurable w s)
    (fun _ => abs_nonneg _) (fun X => ?_)).trans (le_of_eq (by unfold farError; ring))
  rcases le_total ρ |X.1| with h|h
  · rw [rimBend,rim,if_pos h]
    exact le_add_of_nonneg_right (innerCut_nn _ _ (abs_nonneg _))
  rw [lowBend,innerCut,if_pos h]
  exact le_add_of_nonneg_left (rim_nn _ _ (abs_nonneg _))

theorem rowKick_charge (hg : LogSlice g c C a A L) (hf : Density f) (ha : UnitTest ψ)
    (hγ : VerySoft γ) (hρ : 0 < ρ) (hs : FoldAngle s) (hd : δ ∈ Ioc (0:ℝ) π)
    (ht : Expected (spinLaw γ) (rimBend ρ f w s) B) :
    ‖∫ X, rowKick g ψ δ w s X ∂spinLaw γ‖ ≤
      B + (4*(ρ^(γ+3)*slopePrice g w) + farError γ ρ * velocityL1 f g / δ)*s := by
  have he : 0 ≤ farError γ ρ * velocityL1 f g :=
    mul_nonneg (by unfold farError; positivity) (integral_nonneg fun _ => abs_nonneg _)
  have hδ := hd.1
  rcases lt_or_ge s δ with h|h
  · have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi hs.1.le hd.2 h
    have hh (X : Spin) : rowKick g ψ δ w s X = 0 := by
      simp [rowKick,Appendix.mask,not_le.mpr hcos]
    simp only [hh,integral_zero,norm_zero]
    have hh' := hs.1
    have hb := (integral_nonneg fun _ => rim_nn _ _ (abs_nonneg _)).trans ht.le
    have hn := slopePrice_nn g w
    positivity
  refine (rowKick_bound (density_slice hg) ha hγ hδ hs
    (bend_charge hg hf hγ hρ hs ht)).trans ?_
  rw [add_mul]
  refine add_le_add le_rfl (add_le_add le_rfl ?_)
  exact (le_of_eq (div_mul_cancel₀ _ hδ.ne').symm).trans
    (mul_le_mul_of_nonneg_left h (div_nonneg he hδ.le))

theorem FarTurns.row_charge (ht : FarTurns b γ f ρ B)
    (hg : LogSlice g c C a A L) (hf : Density f) (ha : UnitTest ψ)
    (hb : FirstMoment b) (hγ : VerySoft γ) (hρ : 0 < ρ) (w : Velocity) (m : ℕ) :
    ‖row (approximate b γ m) g ψ w‖ ≤ B +
      (4*(ρ^(γ+3)*slopePrice g w) + farError γ ρ * velocityL1 f g / fraction m)*moment b := by
  obtain ⟨G,hi,hh⟩ := ht w
  let K := 4*(ρ^(γ+3)*slopePrice g w) + farError γ ρ * velocityL1 f g / fraction m
  have hj : Expected (angleMeasure b) (fun s => K*s) (K*moment b) :=
    ⟨hb.first.const_mul _,by rw [integral_const_mul,ClassicalUpgrade.moment]⟩
  rw [Fluctuation.approximate,row_draw (approximate_bounded hb.folded hγ m) hγ (density_slice hg) ha]
  refine (norm_integral_le_of_norm_le (hi.add hj).integrable ?_).trans (hi.add hj).le
  filter_upwards [angleMeasure_range hb.folded,hh] with s hs hs'
  exact rowKick_charge hg hf ha hγ hρ hs
    ⟨(fraction_range m).1,(fraction_range m).2.trans (by linarith [Real.two_le_pi])⟩ hs'

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
