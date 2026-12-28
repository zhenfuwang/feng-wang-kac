import FengWangKac.BoltzmannAppendixJoin

/-! # Continuation up to a prescribed time or an amplitude violation -/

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

variable [IsFiniteMeasure ρ]

theorem Segment.extend (hu : Segment ρ γ a u T (2*K) L R)
    (hγ : VerySoft γ) (hp : MaxwellBounds a Λ) (hk : 0 < K)
    (hs : ∀ v, |u T v| ≤ K) :
    ∃ w L' R₀, Segment ρ γ a w (T + lifetime ρ γ a Λ K) (2*K) L' R₀ ∧
      ∀ t ≤ T, w t = u t := by
  obtain ⟨L',R₀,hl,hr,hg⟩ := (hu.guard T ⟨hu.time,le_rfl⟩).restart hu.scale hk hs
  have ht := lifetime_pos ρ γ a hp.base.pos.le hk
  have hv := local_segment hγ hp hg hk (hu.scale.trans hl) ⟨ht.le,le_rfl⟩
  exact ⟨_,L',R₀,(hu.enlarge le_rfl hl hr).joined hv (expansion_zero _ _ _ _),
    fun _ ht' => join_left ht'⟩

/-- Only the amplitude is tested at restart times. The derivative and decay
bounds may be enlarged a finite number of times. -/
theorem continue_until (hγ : VerySoft γ) (hp : MaxwellBounds a Λ)
    (hh : Guard 2 h K L R) (hk : 0 < K) (hl : 1 ≤ L) (ht : 0 ≤ T) :
    ∃ u t L' R₀, t ≤ T ∧ u 0 = h ∧ Segment ρ γ a u t (2*K) L' R₀ ∧
      (t < T → ∃ v, K < |u t v|) := by
  let d := lifetime ρ γ a Λ K
  have hd : 0 < d := lifetime_pos ρ γ a hp.base.pos.le hk
  have hw (n : ℕ) : ∃ u t L' R₀, u 0 = h ∧ Segment ρ γ a u t (2*K) L' R₀ ∧
      ((n:ℝ)*d ≤ t ∨ ∃ v, K < |u t v|) := by
    induction n with
    | zero =>
      exact ⟨_,0,L,R,expansion_zero ρ γ a h,local_segment hγ hp hh hk hl ⟨le_rfl,hd.le⟩,
        Or.inl (by simp)⟩
    | succ n ih =>
      obtain ⟨u,t,L',R₀,h₀,hs,he⟩ := ih
      by_cases hu : ∀ v, |u t v| ≤ K
      · have hnt := he.resolve_right (fun ⟨v,hv⟩ => (hu v).not_gt hv)
        obtain ⟨w,L'',R',hw,hj⟩ := hs.extend hγ hp hk hu
        exact ⟨w,t+d,L'',R',(hj _ hs.time).trans h₀,hw,Or.inl (by
          rw [Nat.cast_succ,add_mul,one_mul]
          exact add_le_add_right hnt _)⟩
      push_neg at hu
      exact ⟨u,t,L',R₀,h₀,hs,Or.inr hu⟩
  obtain ⟨n,hn⟩ := exists_nat_ge (T/d)
  obtain ⟨u,t,L',R₀,h₀,hs,he⟩ := hw n
  rcases le_or_gt T t with hle|hlt
  · exact ⟨u,T,L',R₀,le_rfl,h₀,hs.restrict ⟨ht,hle⟩,fun hf => (lt_irrefl T hf).elim⟩
  exact ⟨u,t,L',R₀,hlt.le,h₀,hs,fun _ =>
    he.resolve_left (not_le.mpr (hlt.trans_le ((div_le_iff₀ hd).mp hn)))⟩

end Regularized
end Appendix

end FengWangKac.Boltzmann
