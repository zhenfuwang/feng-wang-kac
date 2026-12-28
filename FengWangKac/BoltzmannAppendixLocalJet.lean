import FengWangKac.BoltzmannAppendixMixedSeries

/-! # A local solution with two spatial derivatives and a lifespan controlled by the supremum -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

/-- Derivatives at either end of a time interval are understood from inside. -/
def Evolves (u q : ℝ → Velocity → ℝ) (T : ℝ) : Prop :=
  ∀ I : Word, I.length ≤ 2 → ∀ t ∈ Icc (0:ℝ) T, ∀ v,
    HasDerivWithinAt (fun r => partialD I (u r) v) (partialD I (q t) v) (Icc 0 T) t

theorem Evolves.value (h : Evolves u q T) (ht : t ∈ Icc (0:ℝ) T) (v : Velocity) :
    HasDerivWithinAt (fun r => u r v) (q t v) (Icc 0 T) t :=
  h [] (by simp) t ht v

structure Segment (ρ : Measure ℝ) (γ a : ℝ) (u : ℝ → Velocity → ℝ)
    (T K L R : ℝ) : Prop where
  time : 0 ≤ T
  amplitude : 0 < K
  scale : 1 ≤ L
  guard : ∀ t ∈ Icc (0:ℝ) T, Guard 2 (u t) K L R
  equation : Evolves u (fun t => rhs ρ γ a (u t) (u t)) T

def lifetime (ρ : Measure ℝ) (γ a Λ K : ℝ) := 1/2 / (price ρ γ a Λ * K)

theorem lifetime_pos (ρ : Measure ℝ) (γ a : ℝ) (hp : 0 ≤ Λ) (hk : 0 < K) :
    0 < lifetime ρ γ a Λ K :=
  div_pos (by norm_num) (mul_pos (zero_lt_one.trans_le (price_one ρ γ a hp)) hk)

variable [IsFiniteMeasure ρ]

theorem local_segment (hγ : VerySoft γ) (hp : MaxwellBounds a Λ)
    (hh : Guard 2 h K L R) (hk : 0 < K) (hl : 1 ≤ L)
    (ht : T ∈ Icc 0 (lifetime ρ γ a Λ K)) :
    Segment ρ γ a (expansion ρ γ a h) T (2*K) L R := by
  have hc := coefficient_major (ρ := ρ) hγ hp hh hk hl
  have hs (r : ℝ) (hr : r ∈ Icc (0:ℝ) T) : |r| * (price ρ γ a Λ * K) ≤ 1/2 := by
    rw [abs_of_nonneg hr.1]
    exact (le_div_iff₀ hc.growth).mp (hr.2.trans ht.2)
  refine ⟨ht.1,by positivity,hl,fun r hr => hc.guard (hs r hr),?_⟩
  intro I hi t htv v
  have hs' := (hs t htv).trans_lt (by norm_num : (1:ℝ)/2 < 1)
  dsimp only
  rw [← series_rhs hγ hp hc hs']
  exact (hc.mixed hi hs' v).hasDerivWithinAt

theorem Segment.velocity (h : Segment ρ γ a u T K L R) (hγ : VerySoft γ)
    (hp : MaxwellBounds a Λ) (ht : t ∈ Icc (0:ℝ) T) :
    Guard 2 (rhs ρ γ a (u t) (u t)) (price ρ γ a Λ * K * K) L R :=
  guard_rhs hγ hp (h.guard _ ht) (h.guard _ ht) h.scale

omit [IsFiniteMeasure ρ] in
theorem Segment.restrict (h : Segment ρ γ a u T K L R) (ht : t ∈ Icc (0:ℝ) T) :
    Segment ρ γ a u t K L R := by
  have hs : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  exact ⟨ht.1,h.amplitude,h.scale,fun r hr => h.guard r (hs hr),
    fun I hi s hs' v => (h.equation I hi s (hs hs') v).mono hs⟩

end Regularized
end Appendix

end FengWangKac.Boltzmann
