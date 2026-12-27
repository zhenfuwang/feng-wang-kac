import FengWangKac.BoltzmannMatchingMaster
import FengWangKac.BoltzmannBoundedEvolution

/-! # Splitting the evolution of the expected score into two collision classes -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Matching

variable {W₁ W₂ : Rate}

theorem master_add (hw₁ : W₁.pair.Bounded D) (hw₂ : W₂.pair.Bounded K)
    (hc : Combination W W₁ W₂ 1 1) (hm : MeasurableSet A₁) (R : ℝ) (V : Configuration n) :
    master W (observable R A₁) V =
      master W₁ (observable R A₁) V + master W₂ (observable R A₁) V := by
  rw [master,master,master,← mul_add,← pairs_add]
  refine congrArg (_ * ·) (pairs_agree fun i j _ => ?_)
  have h (σ : Direction) :
      W (extract i j V,σ) * jumpDiff i j (observable R A₁) V σ =
      W₁ (extract i j V,σ) * jumpDiff i j (observable R A₁) V σ +
        W₂ (extract i j V,σ) * jumpDiff i j (observable R A₁) V σ := by
    rw [hc,one_mul,one_mul,add_mul]
  exact (integral_congr_ae (ae_of_all surface h)).trans
    (integral_add (jump_integrable hw₁ hm i j R V) (jump_integrable hw₂ hm i j R V))

def drift (X : ℝ → Configuration n → ℝ) (W : Rate) (Φ : Configuration n → ℝ) (t : ℝ) :=
  (n:ℝ)⁻¹ * ∫ r in (0:ℝ)..t, expectation (X r) (master W Φ)

theorem split (hf : GaussianDatum f C a) (hn : 2 ≤ n) (hw : W.pair.Bounded K)
    (hw₁ : W₁.pair.Bounded K₁) (hw₂ : W₂.pair.Bounded K₂)
    (hc : Combination W W₁ W₂ 1 1) (hm : MeasurableSet A₁) (ht : 0 ≤ t) (R : ℝ) :
    let X : ℝ → Configuration n → ℝ := fun r => hf.boundedFlow hn hw r
    let Φ := observable (n := n) R A₁
    (n:ℝ)⁻¹ * expectation (X t) Φ =
      (n:ℝ)⁻¹ * expectation (tensorDensity f) Φ + drift X W₁ Φ t + drift X W₂ Φ t := by
  intro X Φ
  have hΦ : Measurable Φ := observable_meas hm R
  have hB (V) : ‖Φ V‖ ≤ (n:ℝ)/2 := observable_norm hm R V
  have ht₁ := hf.master_time hn hw hw₁ ht hΦ.aestronglyMeasurable hB
  have ht₂ := hf.master_time hn hw hw₂ ht hΦ.aestronglyMeasurable hB
  have he : (∫ r in (0:ℝ)..t, expectation (X r) (master W Φ)) =
      ∫ r in (0:ℝ)..t, expectation (X r) (master W₁ Φ) + expectation (X r) (master W₂ Φ) := by
    refine intervalIntegral.integral_congr (fun r hr => ?_)
    rw [uIcc_of_le ht] at hr
    have hi : Integrable (X r) := (hf.bounded_law hn hw hr.1).integrable
    rw [expectation,expectation,expectation,← integral_add
      (master_product hw₁ hi hΦ.aestronglyMeasurable hB)
      (master_product hw₂ hi hΦ.aestronglyMeasurable hB)]
    exact integral_congr_ae (ae_of_all _ fun V => by
      simp only [Φ,master_add hw₁ hw₂ hc hm,mul_add])
  rw [intervalIntegral.integral_add ht₁ ht₂] at he
  have hu : expectation (X t) Φ = expectation (tensorDensity f) Φ +
      ∫ r in (0:ℝ)..t, expectation (X r) (master W Φ) :=
    hf.bounded_evolution hn hw hΦ hB ht
  rw [hu,he]
  unfold drift X
  ring

end Matching

end FengWangKac.Boltzmann
