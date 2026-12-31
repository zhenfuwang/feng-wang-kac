import FengWangKac.BoltzmannHSLkBudget

/-! # Angular integration of the signed pair estimate -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Uniform
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}


theorem budget_order (h : Relaxation.Order p X Y) (n : ℕ)
    (s α η K : ℝ) (f : Velocity → ℝ) :
    both (budget n s α η K f) p =
      product f f p * (paid n s α η K X Y (speed p) + paid n s α η K Y X (speed p)) := by
  have hr : speed p.swap = speed p := by
    simp only [speed,relative,Prod.fst_swap,Prod.snd_swap]
    exact norm_sub_rev _ _
  rw [both, budget_eq, budget_eq, hr]
  simp only [product, Prod.fst_swap, Prod.snd_swap]
  rcases h.coords with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ring

/-- The one-dimensional power split suffices for all velocity pairs.
The constant on the right is increased by one to pay for the smaller leg. -/
theorem pair_estimate (hf : PositiveDensity f) (hγ : VerySoft γ) (hs : 0 ≤ s)
    (hη : 0 < η) (hK : 1 ≤ K)
    (hq : ∀ r ≥ 0, 2 * bound n * r ^ (γ + 2) ≤ η * r ^ (α + 2) + K)
    (b : Angular) (p : Pair) (σ : Direction) :
    product f f p * (full b γ (p,σ) * mirrorSum (pairSum (test n s)) p σ) ≤
      majorant n s α η (K + 1) f b (p,σ) := by
  obtain ⟨X,Y,h⟩ : ∃ X Y, Relaxation.Order p X Y := by
    rcases le_total (bracket p.2) (bracket p.1) with h | h
    · exact ⟨_,_,h,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,_,h,Or.inr ⟨rfl,rfl⟩⟩
  have he : full b γ (p,σ) = speed p ^ γ * b (cosine p σ) := by
    by_cases hr : speed p = 0
    · have hn : γ ≠ 0 := by linarith only [hγ.2]
      simp [full, isotropic, hr, Real.zero_rpow hn]
    exact full_eq hr b γ σ
  have hu := ordered_estimate hγ hs h hη hK (hq _ (speed_nonneg p)) σ
  have hv := mul_le_mul_of_nonneg_left hu
    (mul_nonneg (product_pos hf p).le (b.nonneg (cosine p σ)))
  rw [he, majorant]
  simp only [budget_order h, secondWeight]
  unfold width at hv
  linarith only [hv]

def priced (n : ℕ) (s : ℝ) (W : Rate) (f : Velocity → ℝ) (x : Event) :=
  W x * (product f f (before x) * collisionChange (test n s) x)

theorem portion_bound (hf : PositiveDensity f) (hγ : VerySoft γ) (hs : 0 ≤ s)
    (hη : 0 < η) (hK : 1 ≤ K)
    (hq : ∀ r ≥ 0, 2 * bound n * r ^ (γ + 2) ≤ η * r ^ (α + 2) + K)
    (he : GoodCut b ε) (p : Pair) (σ : Direction) :
    priced n s (cutoff b γ ε) f (p,σ) +
      priced n s (cutoff b γ ε) f (p,mirror (incoming p) σ) ≤
      (portion b γ ε).indicator (majorant n s α η (K + 1) f b) (p,σ) := by
  have hh : priced n s (cutoff b γ ε) f (p,σ) +
      priced n s (cutoff b γ ε) f (p,mirror (incoming p) σ) =
      product f f p * (cutoff b γ ε (p,σ) * mirrorSum (pairSum (test n s)) p σ) := by
    rw [priced,priced,(he.part hγ).axial]
    simp only [collisionChange,mirrorSum,pairSum,before,after]
    ring
  rw [hh]
  have hr := portion_rate he γ (fun x => mirrorSum (pairSum (test n s)) x.1 x.2) (p,σ)
  dsimp only at hr
  rw [← hr]
  by_cases hx : (p,σ) ∈ portion b γ ε
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    exact pair_estimate hf hγ hs hη hK hq b p σ
  rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero, mul_zero]

end Continuation.Uniform
end FengWangKac.Boltzmann
