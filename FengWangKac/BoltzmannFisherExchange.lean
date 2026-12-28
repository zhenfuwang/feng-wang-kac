import FengWangKac.BoltzmannFisherReaction

/-! # Exchange of the incoming labels in the Fisher variation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem work_self (γ : ℝ) (f : Velocity → ℝ) (p : Pair) : work γ f p p = 0 := by
  rw [work_expand,carry_same,parallel,difference,inner_add_left,inner_add_left,
    inner_sub_left,real_inner_self_eq_norm_sq]
  ring

theorem pairedWork_self (γ : ℝ) (f : Velocity → ℝ) (p : Pair) : pairedWork γ f p p = 0 := by
  rw [pairedWork,pairing,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    ← sq (component f p),channels]
  ring

theorem exchange_work (γ : ℝ) (f : Velocity → ℝ) (hp : speed p ≠ 0) (hq : speed q₀ ≠ 0) :
    work γ f p q₀ + work γ f p.swap q₀.swap = pairedWork γ f p q₀ := by
  have hm (p : Pair) : product f f p.swap = product f f p := mul_comm _ _
  have hd : difference f q₀.swap = -difference f q₀ := (neg_sub _ _).symm
  have ha : parallel f q₀.swap = parallel f q₀ := add_comm _ _
  rw [work_expand,work_expand,hm,hm,ha,hd,incoming_swap hp,incoming_swap hq,
    carry_neg,← sub_eq_add_neg,speed_swap,Prod.fst_swap,pairedWork,← pairing_formula,component]
  simp only [difference,inner_sub_right]
  rw [show ((-incoming p:Direction):Velocity) = -(incoming p:Velocity) from rfl,inner_neg_left]
  ring

theorem exchange_identity (γ : ℝ) (f : Velocity → ℝ) (x : Event) :
    work γ f (before x) (after x) + work γ f (before (exchange x)) (after (exchange x)) =
      pairedWork γ f (before x) (after x) := by
  rw [before_exchange,after_exchange]
  rcases x with ⟨p,σ⟩
  by_cases hp : speed p = 0
  · change work γ f p (outgoing p σ) + work γ f p.swap (outgoing p σ).swap =
      pairedWork γ f p (outgoing p σ)
    rw [unchanged (sub_eq_zero.mp (norm_eq_zero.mp hp)),work_self,work_self,pairedWork_self,zero_add]
  exact exchange_work γ f hp (by rw [after,speed_outgoing]; exact hp)

end Fisher

end FengWangKac.Boltzmann
