import FengWangKac.BoltzmannAppendixRestart

/-! # Joining solution intervals at a common profile, including the time derivative at the join -/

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

def join (u q : ℝ → Velocity → ℝ) (T t : ℝ) := if t ≤ T then u t else q (t-T)

theorem join_left (ht : t ≤ T) : join u q T t = u t := if_pos ht

theorem join_right (he : q 0 = u T) (ht : T ≤ t) : join u q T t = q (t-T) := by
  rcases ht.eq_or_lt with h|h
  · subst t
    rw [join_left le_rfl,sub_self,he]
  exact if_neg (not_le.mpr h)

theorem shift_mem (ht : t ∈ Icc T (T+τ)) : t-T ∈ Icc (0:ℝ) τ :=
  ⟨sub_nonneg.mpr ht.1,sub_le_iff_le_add'.mpr ht.2⟩

theorem derivative_join (_ht : t ∈ Icc (0:ℝ) (T+τ))
    (hl : t ≤ T → HasDerivWithinAt H c (Icc 0 T) t)
    (hr : T ≤ t → HasDerivWithinAt H c (Icc T (T+τ)) t) :
    HasDerivWithinAt H c (Icc 0 (T+τ)) t := by
  rcases lt_trichotomy t T with h|h|h
  · apply (hl h.le).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds h)] with s hs hs'
    exact ⟨hs.1,hs'.le⟩
  · apply ((hl h.le).union (hr h.ge)).mono
    intro s hs
    exact (le_total s T).imp (fun a => ⟨hs.1,a⟩) (fun a => ⟨a,hs.2⟩)
  apply (hr h.le).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds h)] with s hs hs'
  exact ⟨hs'.le,hs.2⟩

theorem shift_derivative {G : ℝ → ℝ} (_ht : t ∈ Icc T (T+τ))
    (hd : HasDerivWithinAt G c (Icc 0 τ) (t-T)) :
    HasDerivWithinAt (fun s => G (s-T)) c (Icc T (T+τ)) t := by
  have hh : HasDerivWithinAt (fun s => s-T) 1 (Icc T (T+τ)) t :=
    ((hasDerivAt_id' t).sub_const T).hasDerivWithinAt
  simpa only [Function.comp_def,mul_one] using hd.comp t hh (fun _ hy => shift_mem hy)

theorem Segment.joined (hu : Segment ρ γ a u T K L R)
    (hq : Segment ρ γ a q τ K L R) (he : q 0 = u T) :
    Segment ρ γ a (join u q T) (T+τ) K L R := by
  refine ⟨add_nonneg hu.time hq.time,hu.amplitude,hu.scale,fun t ht => ?_,?_⟩
  · rcases le_total t T with h|h
    · rw [join_left h]
      exact hu.guard t ⟨ht.1,h⟩
    rw [join_right he h]
    exact hq.guard _ (shift_mem ⟨h,ht.2⟩)
  intro I hi t ht v
  refine derivative_join ht (fun h => ?_) (fun h => ?_)
  · dsimp only
    rw [join_left h]
    exact (hu.equation I hi t ⟨ht.1,h⟩ v).congr_of_mem
      (fun s hs => by rw [join_left hs.2]) ⟨ht.1,h⟩
  have ht' : t ∈ Icc T (T+τ) := ⟨h,ht.2⟩
  dsimp only
  rw [join_right he h]
  exact (shift_derivative ht' (hq.equation I hi _ (shift_mem ht') v)).congr_of_mem
    (fun s hs => by rw [join_right he hs.1]) ht'

end Regularized
end Appendix

end FengWangKac.Boltzmann
