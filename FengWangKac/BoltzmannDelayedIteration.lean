import FengWangKac.BoltzmannDelayedSchedule

/-! # Iteration of the stopped comparison and the cumulative remainder -/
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
variable {Y₂ P₂ R₂ : ℕ → ℝ}

theorem Schedule.iterate (h : Schedule Y₂ R₂) (hl : S.Limit φ u)
    (hs : 0 ≤ s) (hT : T ∈ Icc s (s+Y₂ 0)) (B : Mixture b γ f I U₀) (n : ℕ) :
    mixtureGap B u T ≤ growth b γ u s Y₂ R₂ n * mixtureGap B u (min T (s+Y₂ n)) +
      error b f γ I * remainder b γ u s Y₂ R₂ n := by
  induction n with
  | zero => simp [growth,remainder,min_eq_left hT.2]
  | succ n ih =>
    have h₁ := add_nonneg hs (h.times (n+1)).le
    have h₂ := add_le_add_left (h.order (Nat.le_succ n)) s
    have he := stopped hl h₁ h₂ (hs.trans hT.1) (h.cut n) B
    refine ih.trans ((add_le_add (mul_le_mul_of_nonneg_left he (growth_pos n).le) le_rfl).trans_eq ?_)
    rw [remainder,remainder,Finset.sum_range_succ,growth_succ,bill]
    ring

/-- A positive gap forces a loss in every sufficiently fine partition.
The constants are independent of the number of steps and all cutoff radii. -/
def Necessary (b : Angular) (γ A : ℝ) (u : ℝ → Velocity → ℝ) (s H : ℝ) : Prop :=
  ∃ η > (0:ℝ), ∀ K > (0:ℝ), ∃ δ > (0:ℝ), ∀ Y₂ R₂, Schedule Y₂ R₂ → Y₂ 0 = H →
    ∀ n, Y₂ n < δ → K < growth b γ u s Y₂ R₂ n * (Y₂ n)^(2/A) ∨
      η < remainder b γ u s Y₂ R₂ n

theorem necessary (hl : S.Limit φ u) (hs : 0 ≤ s) (hT : s < T) (ht : T ≤ s+H)
    (ha : 0 < A) (he : γ+2 = -A) (B : Mixture b γ f I U₀)
    (hz : mixtureGap B u s = 0) (hx : 0 < mixtureGap B u T) :
    Necessary b γ A u s H := by
  let G := mixtureGap B u T
  have hg : 0 < G := hx
  have hC := error_nn hl I
  refine ⟨G/(4*(error b f γ I+1)),by positivity,fun K hK => ?_⟩
  obtain ⟨d,hd,h⟩ := Arrival.contact hl hs ha he I (show 0 < G/(4*K) by positivity)
  refine ⟨min d (T-s),lt_min hd (sub_pos.mpr hT),fun Y R hy h₀ n hn => ?_⟩
  obtain ⟨hd',ht'⟩ := lt_min_iff.mp hn
  have hn' := hy.times n
  have hi := h (s+Y n) ⟨by linarith,by linarith⟩ _ B
  rw [hz,mul_zero,zero_add,add_sub_cancel_left] at hi
  have h₁ := hy.iterate hl hs (show T ∈ Icc s (s+Y 0) by rw [h₀]; exact ⟨hT.le,ht⟩) B n
  rw [min_eq_right (by linarith only [ht'] : s+Y n ≤ T)] at h₁
  by_contra! h'
  have h₂ := mul_le_mul_of_nonneg_left hi (growth_pos (b := b) (γ := γ) (u := u)
    (s := s) (Y₂ := Y) (R₂ := R) n).le
  have h₃ := mul_le_mul_of_nonneg_left h'.1 (by positivity : 0 ≤ G/(4*K))
  have h₄ := div_mul_cancel₀ G (by positivity : 4*K ≠ 0)
  have h₅ := mul_le_mul_of_nonneg_left h'.2 hC
  have h₆ := div_mul_cancel₀ G (by positivity : 4*(error b f γ I+1) ≠ 0)
  have h₇ : 0 < G/(4*(error b f γ I+1)) := by positivity
  change G ≤ _ at h₁
  linarith only [hg,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
