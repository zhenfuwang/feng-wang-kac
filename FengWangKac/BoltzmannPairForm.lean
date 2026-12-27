import FengWangKac.BoltzmannJumpForm
import FengWangKac.BoltzmannPairs

/-! # Dirichlet forms on configurations with unordered collision pairs -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}

abbrev State (n : ℕ) := Space (volume : Measure (Configuration n))

theorem pairs_mono {A B : Fin n → Fin n → ℝ}
    (h : ∀ i j, i < j → A i j ≤ B i j) : pairs A ≤ pairs B := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  · next hh => exact h _ _ hh
  exact le_rfl

theorem partner_nonneg (hn : 2 ≤ n) : 0 ≤ ((n:ℝ)-1)⁻¹ := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact inv_nonneg.mpr (by linarith)

def component (hb : W.pair.Bounded L) (i j : Fin n) : Form (State n) :=
  if h : i ≠ j then (Rate.bounded_particle h hb).form
  else ⟨0,by simp,by simp⟩

theorem component_eq (hb : W.pair.Bounded L) (h : i ≠ j) :
    component hb i j = (Rate.bounded_particle h hb).form := dif_pos h

def particleOp (_hn : 2 ≤ n) (hb : W.pair.Bounded L) : State n →L[ℝ] State n :=
  ((n:ℝ)-1)⁻¹ • ∑ i, ∑ j, if i < j then (component hb i j).op else 0

theorem particleOp_pairing (hn : 2 ≤ n) (hb : W.pair.Bounded L) (x y : State n) :
    ⟪particleOp hn hb x,y⟫_ℝ =
      ((n:ℝ)-1)⁻¹ * pairs (fun i j => ⟪(component hb i j).op x,y⟫_ℝ) := by
  simp only [particleOp,ContinuousLinearMap.smul_apply,real_inner_smul_left,
    ContinuousLinearMap.sum_apply,sum_inner,pairs]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split <;> simp

def particleForm (hn : 2 ≤ n) (hb : W.pair.Bounded L) : Form (State n) where
  op := particleOp hn hb
  symm x y := by
    rw [real_inner_comm _ x,particleOp_pairing,particleOp_pairing]
    exact congrArg (_ * ·) (pairs_agree fun i j _ => (component hb i j).cross _ _)
  pos x := by
    rw [particleOp_pairing]
    apply mul_nonneg (partner_nonneg hn)
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    split
    · exact (component hb i j).pos _
    exact le_rfl

theorem particle_energy (hn : 2 ≤ n) (hb : W.pair.Bounded L) (x : State n) :
    (particleForm hn hb).energy x =
      ((n:ℝ)-1)⁻¹ * pairs (fun i j => (component hb i j).energy x) :=
  particleOp_pairing hn hb x x

theorem particle_mono (hn : 2 ≤ n) (hb : W.pair.Bounded L) (hc : W'.pair.Bounded M)
    (h : ∀ p, W p ≤ W' p) (x : State n) :
    (particleForm hn hb).energy x ≤ (particleForm hn hc).energy x := by
  rw [particle_energy,particle_energy]
  apply mul_le_mul_of_nonneg_left _ (partner_nonneg hn)
  apply pairs_mono
  intro i j hij
  rw [component_eq hb hij.ne,component_eq hc hij.ne]
  refine (Rate.bounded_particle hij.ne hb).form_mono (Rate.bounded_particle hij.ne hc)
    (funext fun z => ?_) (fun z => h (event i j z)) x
  rw [Rate.particle_target,Rate.particle_target]

theorem particle_abs (hn : 2 ≤ n) (hb : W.pair.Bounded L) (x : State n) :
    (particleForm hn hb).energy |x| ≤ (particleForm hn hb).energy x := by
  rw [particle_energy,particle_energy]
  apply mul_le_mul_of_nonneg_left _ (partner_nonneg hn)
  apply pairs_mono
  intro i j hij
  rw [component_eq hb hij.ne]
  exact (Rate.bounded_particle hij.ne hb).form_abs x

end FengWangKac.Boltzmann
