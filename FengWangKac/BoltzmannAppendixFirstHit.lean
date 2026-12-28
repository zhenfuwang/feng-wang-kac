import FengWangKac.BoltzmannAppendixWeightMass

/-! # A first threshold time for continuous profiles on unbounded velocity space -/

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

/-- Only one witness for a threshold crossing needs to stay in a fixed ball.
This permits taking a maximum with a spatially constant observable. -/
theorem first_hit (hc : ContinuousOn (Function.uncurry u)
    (Icc 0 T ×ˢ (univ : Set Velocity))) (hi : ∀ v, u 0 v < K)
    (hr : ∀ t ∈ Icc (0:ℝ) T, ∀ v, K ≤ u t v → ∃ w, ‖w‖ ≤ R ∧ K ≤ u t w)
    (hs : s ∈ Icc (0:ℝ) T) (hv : K ≤ u s v) :
    ∃ t ∈ Ioc (0:ℝ) T, (∀ r ∈ Icc (0:ℝ) t, ∀ y, u r y ≤ K) ∧ ∃ w, u t w = K := by
  let S := Icc (0:ℝ) T ×ˢ Metric.closedBall (0:Velocity) R
  let P := S ∩ Function.uncurry u ⁻¹' Ici K
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hsub : S ⊆ Icc (0:ℝ) T ×ˢ (univ : Set Velocity) :=
    fun _ hz => ⟨hz.1,mem_univ _⟩
  have hP : IsCompact P :=
    hS.of_isClosed_subset ((hc.mono hsub).preimage_isClosed_of_isClosed hS.isClosed isClosed_Ici)
      inter_subset_left
  have hw (r) (ht : r ∈ Icc (0:ℝ) T) (y) (hy : K ≤ u r y) : ∃ w, (r,w) ∈ P := by
    obtain ⟨w,hw,he⟩ := hr _ ht _ hy
    exact ⟨w,⟨ht,by simpa [Metric.mem_closedBall] using hw⟩,he⟩
  obtain ⟨w,hw'⟩ := hw s hs v hv
  obtain ⟨⟨t,z⟩,hmin,hm⟩ := hP.exists_isMinOn ⟨(s,w),hw'⟩ continuous_fst.continuousOn
  have ht : t ∈ Icc (0:ℝ) T := hmin.1.1
  have hz : K ≤ u t z := hmin.2
  have ht' : 0 < t := lt_of_le_of_ne ht.1 fun e => by
    subst t
    exact (hi z).not_ge hz
  have he (r) (hr' : r ∈ Icc (0:ℝ) t) (y) : u r y ≤ K := by
    by_contra! hy
    have hc' : ContinuousOn (fun a => u a y) (Icc (0:ℝ) r) :=
      hc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ ha => ⟨⟨ha.1,ha.2.trans (hr'.2.trans ht.2)⟩,mem_univ _⟩)
    obtain ⟨a,ha,ha'⟩ := intermediate_value_Icc hr'.1 hc' (show K ∈ Icc (u 0 y) (u r y) from
      ⟨(hi y).le,hy.le⟩)
    obtain ⟨x,hx⟩ := hw a ⟨ha.1,ha.2.trans (hr'.2.trans ht.2)⟩ y ha'.ge
    have hta : t ≤ a := @hm (a,x) hx
    have har : a = r := le_antisymm ha.2 (hr'.2.trans hta)
    exact hy.ne (har ▸ ha'.symm)
  exact ⟨t,⟨ht',ht.2⟩,he,z,le_antisymm (he t ⟨ht.1,le_rfl⟩ z) hz⟩

end Regularized
end Appendix

end FengWangKac.Boltzmann
