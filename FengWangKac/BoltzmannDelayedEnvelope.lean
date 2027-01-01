import FengWangKac.BoltzmannDelayedRemainder

/-! # An obstruction at scales proportional to the natural cutoff -/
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

def Envelope (b : Angular) (γ A : ℝ) (u : ℝ → Velocity → ℝ)
    (s H ρ K : ℝ) (n : ℕ) : Prop :=
  ∀ i ≤ n, exp (action b γ u (s+lag H i) (s+H) ρ) * lag H i^(2/A) ≤ K

theorem small_remainder (hl : S.Limit φ u) (hs : 0 ≤ s) (hH : 0 < H)
    (ha : 0 < A) (he : γ+2 = -A) (hK : 0 < K) (hc : 0 < c)
    (hρ : ρ ∈ Ioc 0 (c*lag H n^(A⁻¹))) (hw : Envelope b γ A u s H ρ K n) :
    remainder b γ u s (lag H) (fun _ => ρ) n ≤ 2*K*c^(γ+4) := by
  have hg : 0 < γ+4 := by linarith only [S.soft.1]
  have hq : 2 ≤ 2/A := (le_div_iff₀ ha).mpr (by linarith only [he,S.soft.1])
  have hh (i) (hi : i ≤ n) :
      growth b γ u s (lag H) (fun _ => ρ) i * lag H i^(2/A) ≤ K := by
    rw [growth,sum_action hl hs hH hρ.1]
    exact hw i hi
  have hn := lag_pos hH n
  refine (remainder_bound hH hK hρ.1 hq n hh).trans ?_
  have h₁ := Real.rpow_le_rpow hρ.1.le hρ.2 hg.le
  rw [Real.mul_rpow hc.le (by positivity)] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hn.le (1-2/A))
  rw [mul_assoc (c^_),natural ha he hn,mul_one] at h₂
  exact (show _ ≤ 2*K*c^(γ+4) from (le_of_eq (by ring :
    2*(K*ρ^(γ+4))*lag H n^(1-2/A) = 2*K*(ρ^(γ+4)*lag H n^(1-2/A)))).trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))

theorem Necessary.envelope (hn : Necessary b γ A u s H) (hl : S.Limit φ u)
    (hs : 0 ≤ s) (hH : 0 < H) (ha : 0 < A) (he : γ+2 = -A) (hK : 0 < K) :
    ∃ c > (0:ℝ), ∀ᶠ n in atTop, ∀ ρ ∈ Ioc 0 (c*lag H n^(A⁻¹)),
      ¬ Envelope b γ A u s H ρ K n := by
  obtain ⟨η,hη,h⟩ := hn
  obtain ⟨δ,hδ,hh⟩ := h K hK
  have hg : 0 < γ+4 := by linarith only [S.soft.1]
  let c := (η/(2*K))^((γ+4)⁻¹)
  have hc : 0 < c := by unfold c; positivity
  have hx : 2*K*c^(γ+4) = η := by
    rw [show c = (η/(2*K))^((γ+4)⁻¹) by rfl,Real.rpow_inv_rpow (by positivity)
      hg.ne',mul_div_cancel₀ _ (by positivity)]
  refine ⟨c,hc,?_⟩
  filter_upwards [(lag_limit H).eventually (gt_mem_nhds hδ)] with n hδ'
  intro ρ hρ hw
  have hi := grid hH (R₂ := fun _ => ρ) (fun _ => hρ.1)
  rcases hh _ _ hi (by simp [lag]) n hδ' with h₁ | h₁
  · rw [growth,sum_action hl hs hH hρ.1] at h₁
    exact h₁.not_ge (hw n le_rfl)
  exact h₁.not_ge ((small_remainder hl hs hH ha he hK hc hρ hw).trans_eq hx)

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
