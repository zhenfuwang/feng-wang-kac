import FengWangKac.BoltzmannLongThermal

/-! # Characterization of the limiting Maxwellian and conservation along the full flow -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

theorem unique_thermal (hf : LogSlice f c C a A L) (hτ : 0 < τ)
    (h : SameMoments f (thermal τ w)) : w = bulk f ∧ τ = heat f := by
  have ht := Packets.thermal_totals hτ w
  have hm (z : Velocity) : ⟪bulk f,z⟫_ℝ = ⟪w,z⟫_ℝ :=
    (totals_project (totals hf) z).symm.trans ((h.momentum z).trans (totals_project ht z))
  have hw : w = bulk f := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left,hm,sub_self]
  refine ⟨hw,?_⟩
  have he : kinetic f = 3*τ+‖w‖^2 := h.energy.trans ht.energy
  unfold heat
  rw [he,hw]
  ring

theorem conserved (hu : Regular b γ u) (hb : b.Folded) (hγ : VerySoft γ) :
    Conserved u (equilibriumDensity (u 0)) := by
  obtain ⟨_,_,_,_,_,hf⟩ := hu.slice le_rfl
  exact conserved_of_initial hu hb hγ (matching_totals hf)

theorem uniform_of_fisher (hu : Regular b γ u) (hf : LogSlice (u 0) c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hi : FisherMonotone u) (ha : Averaged u (equilibriumDensity (u 0))) :
    let Z := particles hf hb.folded hγ
    (∀ n, 2 ≤ n → WeakMaster b γ (u 0) C a (fun t => Z n t)) ∧ UniformChaos Z u := by
  obtain ⟨_,hB⟩ := hi.cubic hu
  exact chaos_of_averages hu hf hb hγ (heat_pos hf)
    (conserved hu hb.folded hγ) hB ha

end LongTime

end FengWangKac.Boltzmann
