import FengWangKac.BoltzmannHSUacConvex
import FengWangKac.BoltzmannSpreadContinuity

/-! # Regularization of classical trajectories on compact time intervals -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
variable {y z y₀ z₀ a₁ a₂ a₃ a₄ P E U₀ c₀ C₀ a₀ A₀ L₀ : ℝ}
variable {q h j₀ : Velocity → ℝ}

def velocity (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (t : ℝ) :=
  softQ b γ (u t)

def regularize (u : ℝ → Velocity → ℝ) (g : Velocity → ℝ) (δ t : ℝ) :=
  mix δ (u t) g

structure Motion (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (g : Velocity → ℝ)
    (T δ K R : ℝ) : Prop where
  time : 0 < T
  mass : PositiveDensity g
  measurable : Measurable g
  size : δ ∈ Ioc (0:ℝ) (1/2)
  bound : 0 < K
  budget : 0 < R
  folded : b.Folded
  soft : VerySoft γ
  slice : ∀ t ∈ Ioo 0 T, ∃ c C a A L, LogSlice (u t) c C a A L
  mixed : ∀ t ∈ Ioo 0 T, ∃ c C a A L, LogSlice (regularize u g δ t) c C a A L
  lower : ∀ t ∈ Ioo 0 T, ∀ v, δ * g v ≤ regularize u g δ t v
  upper : ∀ t ∈ Ioo 0 T, ∀ v, u t v ≤ K * g v
  speed : ∀ t ∈ Ioo 0 T, ∀ v, ‖velocity b γ u t v‖ ≤ K * g v
  continuous : ∀ v, ContinuousOn (fun t => velocity b γ u t v) (Ioo 0 T)
  equation : ∀ t ∈ Ioo 0 T, ∀ v, HasDerivAt (fun r => u r v) (velocity b γ u t v) t
  charge : ∀ t ∈ Ioo 0 T, ChargeBound (full b γ) (regularize u g δ t) R

theorem broad_datum (ha : 0 < a) :
    ∃ C > (0:ℝ), ∃ L, Datum (bell C a) C a L := by
  let t := 1/(2*a)
  have ht : 0 < t := by unfold t; positivity
  have hd := Damping.thermal_datum ht
  have h₀ : thermal t 0 = bell (thermalScale t) a := by
    funext v
    rw [thermal,sub_zero,show 1/(2*t) = a by unfold t; field_simp]
  rw [h₀,show 1/(2*t) = a by unfold t; field_simp] at hd
  exact ⟨_,hd.amplitude,_,hd⟩

theorem controls (hu : LogSolution b γ u T c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hg : 0 < C₀) :
    ∃ K > (0:ℝ), ∀ t ∈ Ioo (0:ℝ) T, ∀ v,
      u t v ≤ K * bell C₀ (a/2/2) v ∧
      ‖velocity b γ u t v‖ ≤ K * bell C₀ (a/2/2) v := by
  let d := fluxConstant L C a b
  let K := (C + |d|)/C₀
  have hc := hu.initial.bounds.upper_pos
  have ha := hu.initial.bounds.decay
  refine ⟨K,by unfold K; positivity,fun t ht v => ?_⟩
  have hf := hu.slice t (Ioo_subset_Icc_self ht)
  have he : K * bell C₀ (a/2/2) v = bell (C + |d|) (a/2/2) v := by
    unfold bell K
    field_simp
  rw [he]
  refine ⟨(hf.bounds.upper v).trans
    (bell_mono hc.le (le_add_of_nonneg_right (abs_nonneg _)) (by linarith) _),
    (soft_majorant hf hb hγ v).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    ((le_abs_self d).trans (le_add_of_nonneg_left hc.le)) (exp_pos _).le

theorem eventually_small (z : ℝ) : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ*z ≤ 1 := by
  have h := (continuous_id.mul (continuous_const (y := z))).continuousWithinAt
    (s := Ioi 0) (x := 0) |>.tendsto
  change Tendsto (fun x => x*z) _ (𝓝 (0*z)) at h
  rw [zero_mul] at h
  exact (h.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hx => hx.le

theorem scheme_motion (S : Scheme b γ f) (hT : 0 < T) :
    ∃ R > (0:ℝ), ∀ n, ∃ g K, ∀ᶠ δ : ℝ in 𝓝[>] 0,
      Motion (S.law n) (exponent γ n) (S.path n) g T δ K R := by
  obtain ⟨m,hm⟩ := scheme_charge S
  obtain ⟨c₀,hc,A₀,hA,hl⟩ := Partial.scheme_floor S hT.le
  obtain ⟨M,_,hM⟩ := S.moments (2*degree m)
  obtain ⟨R,hR,hr⟩ := hm (floorCost (c₀/2) A₀) (|cubicCap f|+1) (|information f|+1) (|M|+1)
  refine ⟨R,hR,fun n => ?_⟩
  obtain ⟨c,C,a,A,L,hu⟩ := S.regular n T hT.le
  obtain ⟨_,_,_,_,hb,_⟩ := S.angular n
  have hγ := S.kinetic n
  have hh := Third.classical hu hγ hb hT
  obtain ⟨C₀,hC,L₀,hg⟩ := broad_datum (half_pos (half_pos hu.initial.bounds.decay))
  let g := bell C₀ (a/2/2)
  obtain ⟨K,hK,hk⟩ := controls hu hb.folded hγ hC
  refine ⟨g,K,?_⟩
  filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0:ℝ)),
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)),eventually_small (C₀^2),eventually_small (information g),
    eventually_small (Relaxation.moment (2*degree m) g)] with δ hδ he hB hi hM'
  have he' : δ ∈ Ioc (0:ℝ) (1/2) := ⟨hδ,he.le⟩
  have he₀ : δ ∈ Icc (0:ℝ) 1 := ⟨he'.1.le,by linarith⟩
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) := Fisher.slice hh hu (Ioo_subset_Ioc_self ht)
  refine ⟨hT,hg.density,hg.smooth.continuous.measurable,he',hK,hR,hb.folded,hγ,
    fun t ht => S.slice n ht.1.le,
    fun t ht => ⟨_,_,_,_,_,((hd t ht).mix hg he₀).slice⟩,?_,
    fun t ht v => (hk t ht v).1,fun t ht v => (hk t ht v).2,
    fun v => (Spread.collision_continuous hu hb.folded hγ v).mono Ioo_subset_Icc_self,?_,?_⟩
  · intro t ht v
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr he₀.2)
      ((hd t ht).density.pos v).le)
  · intro t ht v
    have hE := hh.equation v t ht
    rw [Decay.collision_self _ _ (hd t ht).density] at hE
    exact hE
  intro t ht
  exact hr n ((hd t ht).mix hg he₀).slice
    (mix_envelope (hd t ht) hg he' hc hA (hl n t (Ioo_subset_Icc_self ht))
      (S.cubic n ht.1.le) (S.information n ht.1.le) (hM n t ht.1.le) hB hi hM')

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
