import FengWangKac.BoltzmannFrequency
import FengWangKac.BoltzmannPairForm
import FengWangKac.BoltzmannFlowLimit

/-!
# Strong convergence for the simultaneous angular and speed cutoff

We use the reverse order on positive cutoff radii. The limit is taken
through all real radii approaching zero from above.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}

abbrev CutoffRadius := Ioc (0:ℝ) (π/2)

def radius (ε : ℝ) : CutoffRadius :=
  if h : ε ∈ Ioc (0:ℝ) (π/2) then ⟨ε,h⟩ else ⟨π/2,half_pos pi_pos,le_rfl⟩

theorem eventually_radius : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioc (0:ℝ) (π/2) :=
  Ioc_mem_nhdsGT (half_pos pi_pos)

theorem radius_limit : Tendsto (fun ε => OrderDual.toDual (radius ε)) (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.2
  intro r
  let a := OrderDual.ofDual r
  filter_upwards [eventually_radius,Ioc_mem_nhdsGT a.property.1] with ε h h'
  change (radius ε).val ≤ a.val
  rw [radius,dif_pos h]
  exact h'.2

def scaleForm (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0) (r : CutoffRadius) : Form (State n) :=
  particleForm hn (cutoff_frequency hb hγ r.property.1 r.property.2)

theorem scale_increasing (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0) :
    Form.Increasing (fun r : CutoffRadiusᵒᵈ => scaleForm hn hb hγ (OrderDual.ofDual r)) := by
  intro r s hrs x
  let a := OrderDual.ofDual r
  let d := OrderDual.ofDual s
  exact particle_mono hn (cutoff_frequency hb hγ a.property.1 a.property.2)
    (cutoff_frequency hb hγ d.property.1 d.property.2)
    (cutoff_mono b γ d.property.1.le (show d.val ≤ a.val from hrs)
      (a.property.2.trans (half_le_self pi_pos.le))) x

def regularized (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0) (ε : ℝ) : Form (State n) :=
  scaleForm hn hb hγ (radius ε)

theorem regularized_eq (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0)
    (hε : 0 < ε) (he : ε ≤ π/2) :
    regularized hn hb hγ ε = particleForm hn (cutoff_frequency hb hγ hε he) := by
  rw [regularized,radius,dif_pos (show ε ∈ Ioc (0:ℝ) (π/2) from ⟨hε,he⟩)]
  rfl

def evolution (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0) (t : ℝ) (x : State n) : State n :=
  limUnder (𝓝[>] (0:ℝ)) (fun ε => (regularized hn hb hγ ε).flow t x)

theorem strong_limit (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0) (ht : 0 ≤ t)
    (x : State n) : Tendsto (fun ε => (regularized hn hb hγ ε).flow t x)
      (𝓝[>] (0:ℝ)) (𝓝 (evolution hn hb hγ t x)) := by
  letI : Nonempty CutoffRadiusᵒᵈ := ⟨OrderDual.toDual (radius 1)⟩
  obtain ⟨y,hy⟩ := (scale_increasing hn hb hγ).flow_limit ht x
  exact tendsto_nhds_limUnder ⟨y,hy.comp radius_limit⟩

@[simp] theorem evolution_zero (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0)
    (x : State n) : evolution hn hb hγ 0 x = x := by
  have ht := strong_limit hn hb hγ le_rfl x
  simp only [Form.flow_zero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end FengWangKac.Boltzmann
