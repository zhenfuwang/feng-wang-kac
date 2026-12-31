import FengWangKac.BoltzmannCenterComparison

/-! # Integrated Fisher dissipation for the time-integrated equation -/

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
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace Center

theorem primitive {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun y => ∫ r in (0:ℝ)..y, F r) (F t) (Icc 0 T) t := by
  have hi : IntervalIntegrable F volume 0 t :=
    (hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hm : StronglyMeasurableAtFilter F (𝓝[Icc 0 T] t) :=
    ⟨Icc 0 T,self_mem_nhdsWithin,hc.aestronglyMeasurable measurableSet_Icc⟩
  letI : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T) hi hm (hc _ ht)

/-- Every loss of center score under collisions contributes to the
Fisher drop. This estimate also covers equality in the sphere condition. -/
theorem integrated (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    information (u t) + (∫ r in s..t, diss b γ (u r)) / 2 ≤ information (u s) := by
  let F := fun r => diss b γ (u r)
  have hc : ContinuousOn F (Icc 0 T) := diss_continuous hu hb.folded hγ
  have hs' : s ∈ Icc 0 T := ⟨hs,hst.trans ht⟩
  have ht' : t ∈ Icc 0 T := ⟨hs.trans hst,ht⟩
  have hi := comparison (J := fun y => (∫ r in (0:ℝ)..y, F r)/2) hu hb hγ hg hd
    (fun _ hx => (primitive hc hx).div_const 2) hs' ht' hst
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hc.mono (Icc_subset_Icc_right hs'.2)).intervalIntegrable_of_Icc hs)
    ((hc.mono (Icc_subset_Icc hs ht)).intervalIntegrable_of_Icc hst)
  change information (u t) + (∫ r in s..t, F r) / 2 ≤ information (u s)
  linarith only [hi,he]

theorem bound (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) (ht : t ∈ Icc 0 T) :
    (∫ r in (0:ℝ)..t, diss b γ (u r)) ≤ 2 * information (u 0) := by
  have hi : 0 ≤ information (u t) :=
    mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)
  linarith only [hi,integrated hu hb hγ hg hd le_rfl ht.1 ht.2]

end Center
end Fisher
end FengWangKac.Boltzmann
