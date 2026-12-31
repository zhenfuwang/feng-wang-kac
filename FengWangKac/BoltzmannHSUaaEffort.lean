import FengWangKac.BoltzmannHSUaaArc

/-! # Dual square-root variation at every time of a viscosity limit -/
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
variable {seq : ℕ → Velocity → ℝ}

theorem square_control (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hB : Expected volume (fun v => f v^3) B) (hi : information f ≤ I)
    (hm : Measurable g) (hg : Expected volume (fun v => g v^2) 1)
    (hn : ∀ v, 0 ≤ g v) (s : ℝ) :
    Expected ((spinLaw γ).prod volume) (angularEffort s f g)
      (Temporal.kernel γ B * (1 + I/2) * |s|) := by
  have hj := Temporal.interval (s := 0) (t := s) (price_joint hf hm)
    (fun z => price_nonneg hf.density g z.1 z.2)
    (fun r _ => price_expected hf hγ hB hi hm hg r)
  rw [zero_sub,abs_neg] at hj
  have ha : Measurable (amplitude f) := (amplitude_c1 hf).continuous.measurable
  have hr : Measurable (rootPair f) :=
    (ha.comp measurable_fst).mul (ha.comp measurable_snd)
  have he (r : ℝ) : Measurable (fun z => rootPair f (orbit r z)) :=
    hr.comp (orbit_preserving γ r).measurable
  have hp : Measurable (fun z : Spin × Velocity => amplitude f (partner z.2 z.1)) := by
    simpa only [Function.comp_def,orbit_zero] using
      ha.comp ((orbit_preserving γ 0).measurable.snd)
  exact hj.mono (((he s).sub (he 0)).abs.mul ((hm.comp measurable_snd).mul hp))
    (fun z => mul_nonneg (abs_nonneg _) (mul_nonneg (hn _) (root_nonneg _ _)))
    (fun z => arc_cost hf hn z s)

theorem varying_root (h : Varying volume seq f) :
    Varying volume (fun n => amplitude (seq n)) (amplitude f) :=
  ⟨fun n => Real.continuous_sqrt.measurable.comp (h.measurable n),
    Real.continuous_sqrt.measurable.comp h.limit,h.tends.mono fun _ hv => hv.sqrt⟩

theorem varying_partner (h : Varying volume seq f) (γ : ℝ) :
    Varying ((spinLaw γ).prod volume)
      (fun n z => seq n (partner z.2 z.1)) (fun z => f (partner z.2 z.1)) := by
  have hh : Varying (volume : Measure Pair) (fun n z => seq n z.2) (fun z => f z.2) :=
    h.compose Measure.quasiMeasurePreserving_snd
  have hac : radialPairs γ ≪ volume := withDensity_absolutelyContinuous _ _
  have hp : Varying (radialPairs γ) (fun n z => seq n z.2) (fun z => f z.2) :=
    ⟨hh.measurable,hh.limit,hac.ae_le hh.tends⟩
  simpa only [Function.comp_def,orbit_zero] using
    hp.compose (orbit_preserving γ 0).quasiMeasurePreserving

theorem varying_effort (h : Varying volume seq f) (hg : Measurable g) (γ s : ℝ) :
    Varying ((spinLaw γ).prod volume) (fun n => angularEffort s (seq n) g)
      (angularEffort s f g) := by
  have hr := varying_root h
  have hh := (hr.orbital γ s).abs_test (hg.comp measurable_snd)
  have hp := varying_partner hr γ
  have he (f : Velocity → ℝ) (z : Spin × Velocity) :
      angularEffort s f g z = |orbitChange s (amplitude f) z| * g z.2 *
        amplitude f (partner z.2 z.1) := by
    rw [angularEffort,factorAt,← mul_assoc]
    rfl
  simp only [funext (he _)]
  exact hh.mul hp

def cost (γ B I : ℝ) := Temporal.kernel γ B * (1 + I/2)

theorem orbit_bound (h : S.Limit φ u) (ht : 0 ≤ t)
    (hm : Measurable g) (hg : Expected volume (fun v => g v^2) 1)
    (hn : ∀ v, 0 ≤ g v) (s : ℝ) :
    Expected ((spinLaw γ).prod volume) (angularEffort s (u t) g)
      (cost γ (cubicCap f) (information f) * |s|) := by
  have hh := varying_effort (h.varying ht) hm γ s
  apply hh.expect (fun z => mul_nonneg (abs_nonneg _) (mul_nonneg (hn _) (root_nonneg _ _)))
    (fun _ _ => mul_nonneg (abs_nonneg _) (mul_nonneg (hn _) (root_nonneg _ _)))
  intro n
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) ht
  exact square_control hf S.soft (S.cubic _ ht) (S.information _ ht) hm hg hn s

def effort (f : Velocity → ℝ) (x : Event) :=
  |difference (amplitude f) x| * amplitude f (before x).2

theorem effort_nn (f : Velocity → ℝ) (x : Event) : 0 ≤ effort f x :=
  mul_nonneg (abs_nonneg _) (root_nonneg _ _)

theorem effort_meas (hf : Measurable f) : Measurable (effort f) := by
  have hr : Measurable (amplitude f) := Real.continuous_sqrt.measurable.comp hf
  exact (difference_meas hr).abs.mul (hr.comp measurable_fst.snd)

def budget (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  cost γ (cubicCap f) (information f) * ClassicalUpgrade.moment b

theorem effort_bound (h : S.Limit φ u) (ht : 0 ≤ t)
    (hm : Measurable g) (hg : Expected volume (fun v => g v^2) 1) (hn : ∀ v, 0 ≤ g v) :
    Expected (full b γ).law (fun x => effort (u t) x * g (before x).1) (budget b γ f) := by
  refine sample_expected S.base γ
    ((effort_meas (h.density t ht).measurable).mul (hm.comp measurable_fst.fst))
    (fun x => mul_nonneg (effort_nn _ _) (hn _)) ?_
  intro s hs
  have hh := orbit_bound h ht hm hg hn s
  rw [abs_of_pos hs.1] at hh
  have he : angularEffort s (u t) g =ᵐ[(spinLaw γ).prod volume] fun z =>
      effort (u t) (eventAt z.2 s z.1) * g (before (eventAt z.2 s z.1)).1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos γ)] with z hz
    rw [effort,difference_eq _ _ _ hz,← orbitChange_eq]
    simp only [angularEffort,orbitChange,rootPair,product,factorAt,eventAt,Decay.fixFirst,
      before,draw_partner]
    ring
  exact ⟨hh.integrable.congr he,(integral_congr_ae he.symm).trans_le hh.le⟩

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
