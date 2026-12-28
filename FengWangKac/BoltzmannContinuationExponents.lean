import FengWangKac.BoltzmannContinuationWeights

/-! # Subcritical interpolation parameters for the loss frequency -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}

structure Scales (γ ν₀ : ℝ) where
  α : ℝ
  ρ : ℝ
  s : ℝ
  κ : ℝ
  χ : ℝ
  exponent : α ∈ Ioo 0 ν₀
  small : α < 1
  power : ρ ∈ Ico 1 3
  fraction : s ∈ Ioo 0 1
  singular : VerySoft κ
  speed : κ*(1-s) = γ
  density : ρ*s + α = 1
  weight : χ*s = 3

theorem scales (hγ : VerySoft γ) (h : -2 < γ + ν₀) : Nonempty (Scales γ ν₀) := by
  obtain ⟨α,hα,hα'⟩ := exists_between (show -γ-2 < min 1 ν₀ from
    lt_min (by linarith [hγ.1]) (by linarith))
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hα'
  have hp : 0 < α := by linarith [hγ.2]
  obtain ⟨s,hs,hs'⟩ := exists_between (show (1-α)/3 < min (1-α) ((γ+3)/3) from
    lt_min (by linarith) (by linarith))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs'
  have h₃ : 0 < s := by linarith
  have h₄ : s < 1 := by linarith
  have hd := sub_pos.mpr h₄
  exact ⟨⟨α,(1-α)/s,s,γ/(1-s),3/s,⟨hp,hb⟩,ha,
    ⟨(le_div_iff₀ h₃).mpr (by linarith),(div_lt_iff₀ h₃).mpr (by linarith)⟩,⟨h₃,h₄⟩,
    ⟨(lt_div_iff₀ hd).mpr (by linarith),(div_le_iff₀ hd).mpr (by linarith [hγ.2])⟩,
    div_mul_cancel₀ _ hd.ne',by rw [div_mul_cancel₀ _ h₃.ne',sub_add_cancel],
    div_mul_cancel₀ _ h₃.ne'⟩⟩

theorem uniform_weighted (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (f : Velocity → ℝ) (T χ : ℝ) (hρ : ρ ∈ Ico (1:ℝ) 3) :
    ∃ K : ℝ, ∀ ⦃τ c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      τ ≤ T → u 0 = f → LogSolution b γ u τ c C a A L →
        ∀ t ∈ Icc 0 τ, Expected volume (weighted χ ρ (u t)) K := by
  obtain ⟨n,hn⟩ := choose_order (show 0 < (3-ρ)/2 by linarith [hρ.2]) χ
  refine ⟨cap b γ f T n + Fisher.cubicCap f,?_⟩
  intro τ c C a A L u hT h0 hu t ht
  subst f
  exact weighted_mean (hu.slice _ ht) hρ
    ⟨Relaxation.weight_int (hu.slice _ ht) (by omega : 0 < 2*(n+1)),
      moments hu hb hγ hg hd hT n t ht⟩ (Fisher.regular_cubic hu hb hγ hg hd ht) hn

end Continuation

end FengWangKac.Boltzmann
