import FengWangKac.KacFisherPropagationApproximateEuler

/-!
# Weak-star compactness with vanishing one-step errors

Each fixed observable is required to have a vanishing residual on
each bounded interval. The convergence may depend on the observable.
One ultrafilter gives simultaneous convergence for all observables
and all times, yielding an actual weak trajectory.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace FengWangKac.KacFisherPropagation.Time
open KacEuler

variable {ι D E : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {T G : D →ₗ[ℝ] E}

private theorem ball_limit (L : Ultrafilter ι) (u : ι → E →L[ℝ] ℝ)
    (hu : ∀ n, ‖u n‖ ≤ 1) :
    ∃ φ : E →L[ℝ] ℝ, ‖φ‖ ≤ 1 ∧ ∀ v, Tendsto (fun n => u n v) L (𝓝 (φ v)) := by
  have he (v : E) : ∃ x : ℝ, |x| ≤ ‖v‖ ∧ Tendsto (fun n => u n v) L (𝓝 x) := by
    let K := Icc (-‖v‖) ‖v‖
    have hc : IsCompact K := isCompact_Icc
    have hb : (↑(L.map (fun n => u n v)) : Filter ℝ) ≤ 𝓟 K := by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      exact Eventually.of_forall fun n => abs_le.mp (action_bound (hu n) v)
    obtain ⟨x,hx,ht⟩ := hc.ultrafilter_le_nhds _ hb
    rw [Ultrafilter.coe_map] at ht
    exact ⟨x,abs_le.mpr hx,ht⟩
  choose g hg hend using he
  let l : E →ₗ[ℝ] ℝ :=
    { toFun := g
      map_add' := fun v w => tendsto_nhds_unique_of_eventuallyEq (hend (v+w))
        ((hend v).add (hend w)) (Eventually.of_forall fun n => map_add (u n) v w)
      map_smul' := fun r v => tendsto_nhds_unique_of_eventuallyEq (hend (r • v))
        (tendsto_const_nhds.mul (hend v)) (Eventually.of_forall fun n => map_smul (u n) r v) }
  have hl (v : E) : ‖l v‖ ≤ 1 * ‖v‖ := by
    rw [one_mul]
    exact hg v
  exact ⟨l.mkContinuous 1 hl,l.mkContinuous_norm_le zero_le_one hl,hend⟩

def index (h t : ℝ) := ⌊t / h⌋₊

theorem index_le {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) : (index h t : ℝ) * h ≤ t :=
  (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht hh.le))

theorem grid_limit {l : Filter ι} {h : ι → ℝ} (hh : ∀ n, 0 < h n)
    (hl : Tendsto h l (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => (index (h n) t : ℝ) * h n) l (𝓝 t) := by
  have ht' := (tendsto_const_nhds (x := t)).sub hl
  rw [sub_zero] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht' tendsto_const_nhds ?_ fun n =>
    index_le (hh n) ht
  intro n
  have he := (div_lt_iff₀ (hh n)).mp (Nat.lt_floor_add_one (t / h n))
  unfold index
  linarith only [he]

private theorem at_zero (g : ℝ → ℝ) {b : ℝ} (hc : Continuous g)
    (hb : ∀ ε > 0, b ≤ g ε) : b ≤ g 0 :=
  ge_of_tendsto (hc.continuousWithinAt (x := 0) (s := Ioi 0))
    ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).mono hb)

theorem compact (L : Ultrafilter ι) {h : ι → ℝ} (hh : ∀ n, 0 < h n)
    (hl : Tendsto h L (𝓝 0)) (u : ι → ℕ → E →L[ℝ] ℝ) (hu : ∀ n k, ‖u n k‖ ≤ 1)
    (hs : ∀ (x : D) (M : ℝ), 0 ≤ M → ∀ ε > 0, ∀ᶠ n in L, Step T G (u n) (h n) M ε x) :
    ∃ (v : E →L[ℝ] ℝ) (a : Trajectory T G v),
      ∀ t w, Tendsto (fun n => u n (index (h n) t) w) L (𝓝 (a.value t w)) := by
  choose f hf hend using fun t => ball_limit L (fun n => u n (index (h n) t)) (fun n => hu n _)
  have hd (s t : ℝ) (h₁ : 0 ≤ s) (h₂ : 0 ≤ t) :
      Tendsto (fun n => (index (h n) t : ℝ) * h n - (index (h n) s : ℝ) * h n) L (𝓝 (t-s)) :=
    (grid_limit hh hl h₂).sub (grid_limit hh hl h₁)
  refine ⟨f 0,⟨f,hf,rfl,?_,?_⟩,hend⟩
  · intro x s t h₁ h₂
    let g := fun ε : ℝ => |t-s| * (‖G x‖ + ε)
    suffices |f t (T x) - f s (T x)| ≤ g 0 by simpa only [g,add_zero] using this
    apply at_zero g (by unfold g; fun_prop)
    intro ε hε
    refine le_of_tendsto_of_tendsto ((hend t (T x)).sub (hend s (T x))).abs
      ((hd s t h₁ h₂).abs.mul_const (‖G x‖ + ε)) ?_
    filter_upwards [hs x (max s t) (h₁.trans (le_max_left _ _)) ε hε] with n hx
    exact lipschitz (hu n) (hh n) ((index_le (hh n) h₁).trans (le_max_left s t))
      ((index_le (hh n) h₂).trans (le_max_right s t)) hx
  · intro x y s t h₁ h₂
    let g := fun ε : ℝ => |t-s| * (ε + (2 * ‖G x - T y‖ + |t-s| * (‖G y‖ + ε)))
    suffices |f t (T x) - f s (T x) - (t-s)*f s (G x)| ≤ g 0 by
      simpa only [g,add_zero,zero_add] using this
    apply at_zero g (by unfold g; fun_prop)
    intro ε hε
    have d := hd s t h₁ h₂
    have ha : Tendsto (fun n => |(index (h n) t : ℝ) * h n - (index (h n) s : ℝ) * h n| *
        (ε + (2 * ‖G x - T y‖ + |(index (h n) t : ℝ) * h n -
        (index (h n) s : ℝ) * h n| * (‖G y‖ + ε)))) L (𝓝 (g ε)) :=
      d.abs.mul (tendsto_const_nhds.add (tendsto_const_nhds.add (d.abs.mul_const _)))
    refine le_of_tendsto_of_tendsto
      (((hend t (T x)).sub (hend s (T x))).sub (d.mul (hend s (G x)))).abs ha ?_
    have hM := h₁.trans (le_max_left s t)
    filter_upwards [hs x _ hM ε hε,hs y _ hM ε hε] with n hx hy
    exact taylor (hu n) (hh n) ((index_le (hh n) h₁).trans (le_max_left s t))
      ((index_le (hh n) h₂).trans (le_max_right s t)) hx hy hε.le

end FengWangKac.KacFisherPropagation.Time
