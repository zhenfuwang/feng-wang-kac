import FengWangKac.BoltzmannMasterTest
import FengWangKac.BoltzmannJumpDuality
import FengWangKac.BoltzmannPairForm

/-! # Identification of the particle form with the master equation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}

theorem particle_duality (hn : 2 ≤ n) (hb : W.pair.Bounded L)
    (hf : MemLp F 2) (hg : MemLp G 2) :
    ⟪(particleForm hn hb).op (hf.toLp F),hg.toLp G⟫_ℝ = -(∫ V, G V * master W F V) := by
  have hi (i j : Fin n) (h : i ≠ j) : Integrable (fun V => G V * step W i j F V) := by
    rw [step_eq W h]
    exact (Rate.bounded_particle h hb).integrable_test hf hg
  rw [particleForm,particleOp_pairing,pairing_formula W F G hi,← mul_neg]
  congr 1
  simp only [pairs,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  · next h =>
      rw [component_eq hb h.ne,step_eq W h.ne]
      exact (Rate.bounded_particle h.ne hb).duality hf hg
  exact (neg_zero).symm

theorem particle_test (hn : 2 ≤ n) (hb : W.pair.Bounded L) (x : State n)
    (hg : MemLp G 2) :
    ⟪(particleForm hn hb).op x,hg.toLp G⟫_ℝ = -(∫ V, x V * master W G V) := by
  rw [Form.cross]
  simpa only [Lp.toLp_coeFn] using particle_duality hn hb hg (Lp.memLp x)

theorem invariant_energy (hn : 2 ≤ n) (hb : W.pair.Bounded L)
    {g : Velocity × ℝ → ℝ} (hg : MemLp (g ∘ momentumEnergy (N := n)) 2) :
    (particleForm hn hb).energy (hg.toLp _) = 0 := by
  rw [Form.energy,particle_duality hn hb hg hg]
  simp only [master_invariant,mul_zero,integral_zero,neg_zero]

end FengWangKac.Boltzmann
