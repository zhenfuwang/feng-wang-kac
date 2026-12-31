import FengWangKac.BoltzmannHSLvSum
import FengWangKac.BoltzmannSymmetry

/-! # Kac dynamics preserve convex constraints inherited from one-pair resolvents -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

local instance : Nonempty CutoffRadiusᵒᵈ := ⟨OrderDual.toDual (radius 1)⟩

def single (hb : b.Folded) (hγ : γ ≤ 0) (i j : Fin n) (r : CutoffRadiusᵒᵈ) :=
  component (cutoff_frequency hb hγ (OrderDual.ofDual r).property.1
    (OrderDual.ofDual r).property.2) i j

theorem single_increasing (hb : b.Folded) (hγ : γ ≤ 0) (hij : i ≠ j) :
    Form.Increasing (single hb hγ i j) := by
  intro r s hrs x
  let a := OrderDual.ofDual r
  let d := OrderDual.ofDual s
  unfold single
  rw [component_eq _ hij,component_eq _ hij]
  refine Jump.Bounded.form_mono _ _ (funext fun z => ?_) (fun z =>
    cutoff_mono b γ d.property.1.le (show d.val ≤ a.val from hrs)
      (a.property.2.trans (half_le_self pi_pos.le)) (event i j z)) x
  rw [Rate.particle_target,Rate.particle_target]

/-- Only exchangeable states have to be tested at each individual collision pair. -/
def Stable (hb : b.Folded) (hγ : γ ≤ 0) (C : Set (State n)) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ h, ∀ hh : 0 < h, ∀ x ∈ C, ExchangeableDensity x →
    step (single hb hγ i j) hh.le x ∈ C

def Symmetric (C : Set (State n)) : Prop :=
  ∀ ρ : Equiv.Perm (Fin n), MapsTo (perm ρ) C C

private def combined (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0)
    (r : CutoffRadiusᵒᵈ) := scaleForm hn hb hγ (OrderDual.ofDual r)

private theorem combined_symmetry (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0)
    (hh : 0 ≤ h) (hx : ExchangeableDensity x) :
    ExchangeableDensity ⇑(step (combined hn hb hγ) hh x) := by
  apply (exchangeable_iff _).mpr
  intro ρ
  have ht := step_limit (scale_increasing hn hb hγ) hh x
  refine tendsto_nhds_unique_of_eventuallyEq
    (((perm ρ).continuous.tendsto _).comp ht) ht ?_
  exact Eventually.of_forall fun r => Form.step_symmetry (perm ρ)
    (fun z => (perm_energy hn (cutoff_frequency hb hγ (OrderDual.ofDual r).property.1
      (OrderDual.ofDual r).property.2) ρ z).le) hh ((exchangeable_iff x).mp hx ρ)

private theorem combined_mem (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0)
    (hc : IsClosed C) (hv : Convex ℝ C) (hs : Symmetric C) (hd : Stable hb hγ C)
    (hh : 0 < h) (hx : x ∈ C) (he : ExchangeableDensity x) :
    step (combined hn hb hγ) hh.le x ∈ C := by
  have hy := combined_symmetry hn hb hγ hh.le he
  obtain ⟨z,hz⟩ := project hc hv hx (step (combined hn hb hγ) hh.le x)
  have hz' : ExchangeableDensity z := (exchangeable_iff z).mpr fun ρ =>
    hz.fixed _ (hs ρ) ((exchangeable_iff _).mp hy ρ)
  refine step_mem (scale_increasing hn hb hγ) hh hx hz ?_
  refine smaller_sum hn (fun r : CutoffRadiusᵒᵈ => cutoff_frequency hb hγ
    (OrderDual.ofDual r).property.1 (OrderDual.ofDual r).property.2)
      (fun _ _ hp => single_increasing hb hγ hp.ne) ?_
  exact fun i j hij => smaller_of_step (single_increasing hb hγ hij.ne) hz
    fun k hk => hd i j hij.ne k hk z hz.mem hz'

theorem exchangeable_closed : IsClosed {x : State n | ExchangeableDensity x} := by
  simp_rw [exchangeable_iff]
  rw [setOf_forall]
  exact isClosed_iInter fun ρ => isClosed_eq (perm ρ).continuous continuous_id

theorem evolution_mem (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0)
    (hc : IsClosed C) (hv : Convex ℝ C) (hs : Symmetric C) (hd : Stable hb hγ C)
    (ht : 0 ≤ t) (hx : x ∈ C) (he : ExchangeableDensity x) :
    evolution hn hb hγ t x ∈ C := by
  have hm : Form.Increasing (combined hn hb hγ) := scale_increasing hn hb hγ
  obtain ⟨y,hy⟩ := hm.flow_limit ht x
  have heq : evolution hn hb hγ t x = y :=
    tendsto_nhds_unique (strong_limit hn hb hγ ht x) (hy.comp radius_limit)
  rw [heq]
  exact (flow_limit_mem hm (hc.inter exchangeable_closed)
    (fun k hk _ hz => ⟨combined_mem hn hb hγ hc hv hs hd hk hz.1 hz.2,
      combined_symmetry hn hb hγ hk.le hz.2⟩) ht ⟨hx,he⟩ hy).1

end ParticleFI
end FengWangKac.Boltzmann
