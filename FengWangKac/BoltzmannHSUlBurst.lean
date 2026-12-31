import FengWangKac.BoltzmannHSUlBackward

/-! # Local bounds for subsequences and exceptional times -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
/-- Every neighborhood of a burst time contains arbitrarily large values
of every sufficiently late member of the approximating family. -/
def Burst (paths : ℕ → ℝ → Velocity → ℝ) (t : ℝ) : Prop :=
  ∀ δ > (0:ℝ), ∀ M : ℝ, ∀ᶠ n in atTop,
    ∃ s ∈ Metric.ball t δ, ∃ v, M < paths n s v

theorem not_burst (h : ¬ Burst paths t) :
    ∃ δ > (0:ℝ), ∃ M > (0:ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ n, ∀ s ∈ Metric.ball t δ, ∀ v, paths (φ n) s v ≤ M := by
  unfold Burst at h
  push Not at h
  obtain ⟨δ,hδ,M,hm⟩ := h
  rw [not_eventually] at hm
  obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop hm
  push Not at h
  exact ⟨δ,hδ,|M|+1,by positivity,φ,hφ,fun n s hs v =>
    (h n s hs v).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))⟩

theorem closed_burst (paths : ℕ → ℝ → Velocity → ℝ) :
    IsClosed {t | Burst paths t} := by
  rw [← isOpen_compl_iff,Metric.isOpen_iff]
  intro t ht
  obtain ⟨δ,hδ,M,_,φ,hφ,h⟩ := not_burst ht
  refine ⟨δ,hδ,?_⟩
  intro r hr hb
  have hh := (show Burst paths r from hb) (δ-dist r t) (sub_pos.mpr (Metric.mem_ball.mp hr)) M
  obtain ⟨n,s,hs,v,hv⟩ := (hφ.tendsto_atTop.eventually hh).exists
  have hd : dist s t < δ := (dist_triangle _ _ _).trans_lt
    (by linarith only [Metric.mem_ball.mp hs])
  exact hv.not_ge (h n s hd v)

end FengWangKac.Boltzmann.Continuation.Partial
