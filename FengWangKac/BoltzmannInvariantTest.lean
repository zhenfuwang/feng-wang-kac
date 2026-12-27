import FengWangKac.BoltzmannEnvelope

/-! # Conservation of square-integrable functions of the joint invariants -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}

theorem Form.conserved_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : Form E} {v : E} (hv : A.energy v = 0) (ht : 0 ≤ t)
    (u : E) : ⟪A.flow t u,v⟫_ℝ = ⟪u,v⟫_ℝ := by
  have hk : IsClosed {w : E | ⟪w,v⟫_ℝ = ⟪u,v⟫_ℝ} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  refine A.flow_closed hk (fun h hh w hw => ?_) ht (show ⟪u,v⟫_ℝ = _ from rfl)
  have he := congrArg (fun z => ⟪z,v⟫_ℝ) (A.step_eq hh w)
  simp only [inner_add_left,real_inner_smul_left,A.symm _ v,Form.op_eq_zero hv,inner_zero_right,
    mul_zero,add_zero] at he
  exact he.trans hw

variable {g : Velocity × ℝ → ℝ}

theorem cutoff_invariant (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0) (ε : ℝ)
    (ht : 0 ≤ t) (x : State n) (hg : MemLp (g ∘ momentumEnergy (N := n)) 2) :
    ⟪(regularized hn hb hγ ε).flow t x,hg.toLp _⟫_ℝ = ⟪x,hg.toLp _⟫_ℝ :=
  Form.conserved_inner (invariant_energy hn
    (cutoff_frequency hb hγ (radius ε).property.1 (radius ε).property.2) hg) ht x

theorem limit_invariant (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0) (ht : 0 ≤ t)
    (x : State n) (hg : MemLp (g ∘ momentumEnergy (N := n)) 2) :
    ⟪evolution hn hb hγ t x,hg.toLp _⟫_ℝ = ⟪x,hg.toLp _⟫_ℝ := by
  have he := (strong_limit hn hb hγ ht x).inner
    (tendsto_const_nhds (x := hg.toLp _)) (𝕜 := ℝ)
  simp only [cutoff_invariant hn hb hγ _ ht x hg] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

theorem test_eq (x : State n) (hg : MemLp G 2) :
    ⟪x,hg.toLp G⟫_ℝ = ∫ V, G V * x V := by
  rw [pairing]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with V hv
  rw [hv,mul_comm]

end FengWangKac.Boltzmann
