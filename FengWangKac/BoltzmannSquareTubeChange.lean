import FengWangKac.BoltzmannSquareTubeAngle

/-! # Disintegration of the signed angular increment for any positive representative -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.PacketsTest
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
open Packets Matching
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

def change (W : Rate) (g : Velocity → ℝ) (p : Pair) :=
  ∫ σ, W (p,σ) * Viscosity.difference g (p,σ) ∂surface

theorem change_eq (hg : PositiveDensity g) (W : Rate) (p : Pair) :
    change W g p = Boltzmann.excess W g p * product g g p := by
  rw [excess_product hg,Jump.generator]
  simp only [change,Jump.move,Rate.pair_target]
  rfl

theorem outgoing_eq (he : g =ᵐ[volume] f) :
    ∀ᵐ p : Pair, ∀ᵐ σ ∂surface, outgoingMass g (p,σ) = outgoingMass f (p,σ) := by
  have hi : ∀ᵐ z ∂events, product g g z.1 = product f f z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (product_ae he)
  have ha := reversal_preserving.quasiMeasurePreserving.ae hi
  filter_upwards [Measure.ae_ae_of_ae_prod ha] with p hp
  filter_upwards [hp] with σ hσ
  change product g g (reverse (p,σ)).1 = product f f (reverse (p,σ)).1 at hσ
  rw [reverse_left] at hσ
  exact hσ

theorem rows (hi : Integrable (Viscosity.difference g) W.law) :
    Integrable (fun x => W x * Viscosity.difference g x) events :=
  W.pair.law_integrable.mp hi

theorem compare_ae (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ) (hν : ν₀ < 1)
    (hf : LogSlice f c C a A L) (he : g =ᵐ[volume] f) (hg : PositiveDensity g)
    (hi : Integrable (Viscosity.difference g) (full b γ).law) (hr : 100 ≤ R) :
    ∀ᵐ p ∂volume.restrict (tube R 6), averagedGain (largeRate b γ) g p ≤
      change (full b γ) g p + tax b γ L R * product g g p := by
  have hj : Integrable (fun z => largeRate b γ z * outgoingMass g z) events :=
    (largeRate b γ).pair.law_integrable.mp ((plain hg).outgoing (largeRate_bounded hb hγ))
  filter_upwards [ae_restrict_mem (tube_open R 6).measurableSet,
    ae_restrict_of_ae (product_ae he),ae_restrict_of_ae (outgoing_eq he),
    ae_restrict_of_ae (rows hi).prod_right_ae,ae_restrict_of_ae hj.prod_right_ae,
    ae_restrict_of_ae (gain_ae (largeRate b γ) he)] with p hp h₁ h₂ h₃ h₄ h₅
  have hd : (fun σ => full b γ (p,σ) * Viscosity.difference g (p,σ)) =ᵐ[surface]
      (fun σ => full b γ (p,σ) * Viscosity.difference f (p,σ)) := by
    filter_upwards [h₂] with σ hσ
    change _ * (outgoingMass g (p,σ) - product g g p) =
      _ * (outgoingMass f (p,σ) - product f f p)
    rw [h₁,hσ]
  rw [h₅,h₁,change,integral_congr_ae hd]
  refine compare hb hγ hν hf hr hp (h₃.congr hd) (h₄.congr ?_)
  filter_upwards [h₂] with σ hσ
  exact congrArg (largeRate b γ (p,σ) * ·) hσ

end Continuation.Fluctuation.PacketsTest
end FengWangKac.Boltzmann
