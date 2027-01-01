import FengWangKac.BoltzmannGradientChaosObstruction
import FengWangKac.BoltzmannArrivalContact

/-! # Exponential stability for mixtures with an integrable rate -/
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
open Continuation.PairLimit
namespace Delayed
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev
open TopologicalSpace

open Continuation.PairLimit Continuation.Partial
open Real
variable {J₂ A₂ H₂ C₀ L₂ G₂ δ₁ δ₂ : ℝ}

theorem partition (h : Subsolution B₂ Z C s t) (ht : s ≤ t)
    (hd : 0 ≤ d) (n : ℕ) (hb : (∫ r in Ioc s t, B₂ r) ≤ (n:ℝ)*(d/(1+d))) :
    C + (∫ r in Ioc s t, B₂ r * Z r) ≤ (1+d)^n * C := by
  induction n generalizing t with
  | zero =>
    have he := h.increment (a := s) ⟨le_rfl,ht⟩ hb
    simpa using he
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hb
    obtain ⟨a,ha,h₁,h₂⟩ := budget_split h.rate ht (by positivity) (by positivity) hb
    have hx := ih (h.restrict ha.2) ha.1 h₁
    have hy := h.increment ha h₂
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hy
    rw [pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity))
    have hz := segment_add h.weight ha
    linarith only [hy,hz,congrArg (fun z : ℝ => d*z) hz]

theorem subdivision (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ d ≥ (0:ℝ), a ≤ (n:ℝ)*(d/(1+d)) ∧ (1+d)^n ≤ exp (a+ε) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (a*(a+ε)/ε)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  let d := (a+ε)/n
  have hd : 0 < d := by unfold d; positivity
  have he : (n:ℝ)*d = a+ε := mul_div_cancel₀ _ hn'.ne'
  refine ⟨n,d,hd.le,?_,?_⟩
  · rw [← mul_div_assoc,he,le_div_iff₀ (by positivity)]
    have hi : a*d ≤ ε := by
      unfold d
      rw [← mul_div_assoc,div_le_iff₀ hn']
      linarith only [(div_lt_iff₀ hε).mp hn]
    linarith
  rw [← he,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp d]) _

theorem gronwall (h : Subsolution B₂ Z C s t) (ht : s ≤ t) :
    Z t ≤ exp (∫ r in Ioc s t, B₂ r) * C := by
  have hC : 0 ≤ C := (h.nonneg s ⟨le_rfl,ht⟩).trans (by
    simpa using h.estimate s ⟨le_rfl,ht⟩)
  have h₀ := integral_nonneg_of_ae h.pos
  have hlim : Tendsto (fun ε => exp ((∫ r in Ioc s t, B₂ r)+ε)*C) (𝓝[>] (0:ℝ))
      (𝓝 (exp (∫ r in Ioc s t, B₂ r)*C)) := by
    simpa using (show Continuous (fun ε => exp ((∫ r in Ioc s t, B₂ r)+ε)*C)
      by fun_prop).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨n,d,hd,hb,he⟩ := subdivision h₀ hε
  exact (h.upper (right_mem_Icc.mpr ht)).trans
    ((partition h ht hd n hb).trans (mul_le_mul_of_nonneg_right he hC))

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
