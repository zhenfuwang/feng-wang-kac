import FengWangKac.KacEulerDiscrete

/-!
# A common weak-star limit for the Euler chains

Fix an ultrafilter refining the tails of the natural numbers. Every
scalar evaluation in the dual unit ball then has a limit. Using this
same ultrafilter at every time preserves the two-time estimates without
a separability or completeness assumption on the test space.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace FengWangKac.KacEuler

variable {D E : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {T G : D →ₗ[ℝ] E}

private theorem ball_limit (L : Ultrafilter ℕ) (u : ℕ → E →L[ℝ] ℝ)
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

private def mesh (n : ℕ) := 1 / ((n : ℝ) + 1)

private theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

private def index (n : ℕ) (t : ℝ) := ⌊t / mesh n⌋₊

private theorem grid_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => (index n t : ℝ) * mesh n) atTop (𝓝 t) := by
  have hm : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := (tendsto_const_nhds (x := t)).sub hm
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds ?_ ?_
  · intro n
    have he := (div_lt_iff₀ (mesh_pos n)).mp (Nat.lt_floor_add_one (t / mesh n))
    unfold index
    linarith only [he]
  · intro n
    exact (le_div_iff₀ (mesh_pos n)).mp (Nat.floor_le (div_nonneg ht (mesh_pos n).le))

/-- The expansion at s uses any test y whose image approximates G x. -/
structure Trajectory (T G : D →ₗ[ℝ] E) (ℓ : E →L[ℝ] ℝ) where
  value : ℝ → E →L[ℝ] ℝ
  bounded : ∀ t, ‖value t‖ ≤ 1
  initial : value 0 = ℓ
  lipschitz : ∀ x s t, 0 ≤ s → 0 ≤ t →
    |value t (T x) - value s (T x)| ≤ |t - s| * ‖G x‖
  taylor : ∀ x y s t, 0 ≤ s → 0 ≤ t →
    |value t (T x) - value s (T x) - (t-s) * value s (G x)| ≤
      |t-s| * (2 * ‖G x - T y‖ + |t-s| * ‖G y‖)

theorem trajectory_exists
    (step : ∀ h : ℝ, 0 < h → ∀ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ ≤ 1 →
      ∃ φ : E →L[ℝ] ℝ, ‖φ‖ ≤ 1 ∧ ∀ x, φ (T x - h • G x) = ℓ (T x))
    {ℓ : E →L[ℝ] ℝ} (hℓ : ‖ℓ‖ ≤ 1) : Nonempty (Trajectory T G ℓ) := by
  let v (n : ℕ) := Classical.choice (chain_exists (mesh_pos n) (step _ (mesh_pos n)) hℓ)
  let u (n : ℕ) (t : ℝ) := (v n).value (index n t)
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have hL : (↑L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  choose f hf hf' using fun t => ball_limit L (fun n => u n t) (fun n => (v n).bounded _)
  have hd (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      Tendsto (fun n => (index n t : ℝ) * mesh n - (index n s : ℝ) * mesh n) L (𝓝 (t-s)) :=
    ((grid_limit ht).sub (grid_limit hs)).mono_left hL
  refine ⟨⟨f,hf,?_,?_,?_⟩⟩
  · ext w
    apply tendsto_nhds_unique_of_eventuallyEq (hf' 0 w) tendsto_const_nhds
    exact Eventually.of_forall fun n => by simp [u,index,(v n).initial]
  · intro x s t hs ht
    refine le_of_tendsto_of_tendsto ((hf' t (T x)).sub (hf' s (T x))).abs
      ((hd s t hs ht).abs.mul_const ‖G x‖) (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [← sub_mul,abs_mul,abs_of_pos (mesh_pos n)]
    exact (v n).lipschitz x (index n s) (index n t)
  · intro x y s t hs ht
    have he := hd s t hs ht
    refine le_of_tendsto_of_tendsto
      (((hf' t (T x)).sub (hf' s (T x))).sub (he.mul (hf' s (G x)))).abs
      (he.abs.mul (tendsto_const_nhds.add (he.abs.mul_const ‖G y‖))) ?_
    exact Eventually.of_forall fun n => (v n).taylor x y (index n s) (index n t)

end FengWangKac.KacEuler
