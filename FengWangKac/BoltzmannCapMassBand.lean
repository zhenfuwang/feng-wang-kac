import FengWangKac.BoltzmannCapMassBox

/-! # Localizing a dyadic velocity band to two thin shells -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

def slow (d : ℝ) := {p : Pair | speed p ≤ d}
def band (d : ℝ) := {p : Pair | d/2 < speed p ∧ speed p ≤ d}

theorem slow_meas (d : ℝ) : MeasurableSet (slow d) :=
  measurableSet_le continuous_speed.measurable measurable_const

theorem band_meas (d : ℝ) : MeasurableSet (band d) :=
  (measurableSet_lt measurable_const continuous_speed.measurable).inter (slow_meas _)

theorem difference_eq (hi : Integrable (test f x r) (full b γ).law) (hd : 0 < d) :
    drift b γ f x r (slow d)-drift b γ f x r (slow (d/2)) =
      drift b γ f x r (band d) := by
  have he : slow d = band d ∪ slow (d/2) := by
    ext p
    change speed p ≤ d ↔ d/2 < speed p ∧ speed p ≤ d ∨ speed p ≤ d/2
    constructor
    · exact fun h => (lt_or_ge (d/2) (speed p)).imp (fun k => ⟨k,h⟩) id
    · exact fun h => h.elim And.right (fun h => h.trans (half_lt_self hd).le)
  rw [he,drift_add hi (slow_meas _) (disjoint_left.mpr
    (show ∀ p ∈ band d, p ∉ slow (d/2) from fun _ h h' => h.1.not_ge h')),add_sub_cancel_right]

theorem band_bound (hi : Integrable (test f x r) (full b γ).law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ)
    (hr : 0 < r) (hd : 0 < d) :
    |drift b γ f x r (band d)| ≤
      ((d/2)^(γ+1)/r * G)*(∫ v in shell x r (2*d), f v)^2 := by
  let E := shell x r (2*d)
  let U := band d ∩ (E ×ˢ E)
  have hu : MeasurableSet U := (band_meas d).inter ((shell_meas _ _ _).prod (shell_meas _ _ _))
  have hz : drift b γ f x r (band d \ U) = 0 := by
    apply drift_swap_zero hi ((band_meas d).diff hu)
    · intro p
      have h : speed p.swap = speed p := norm_sub_rev p.2 p.1
      simp only [U,band,mem_diff,mem_inter_iff,mem_setOf_eq,h,mem_prod,Prod.fst_swap,Prod.snd_swap]
      tauto
    intro p hp σ
    by_contra hn
    exact hp.2 ⟨hp.1,boundary_both hr hp.1.2 hn⟩
  have he : band d = (band d \ U) ∪ U := (diff_union_of_subset (inter_subset_left
    (s := band d) (t := E ×ˢ E))).symm
  rw [he,drift_add hi hu disjoint_sdiff_left,hz,zero_add]
  exact box_bound hi hf hb hγ hr (half_pos hd) hu (shell_meas _ _ _)
    fun _ hp _ => ⟨hp.1.1.le,hp.2⟩

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
