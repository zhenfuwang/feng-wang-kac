import FengWangKac.BoltzmannHSEUnique

/-! # Continuation by a uniform a priori Gaussian upper estimate

The local lifetime depends on the two upper constants alone. This allows
arbitrarily many restarts even when the lower constants deteriorate.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann.HSE
open HardRelaxation

variable {u u' : ℝ → Velocity → ℝ} {f g : Velocity → ℝ}
variable {c C a A c' C' a' A' K E T S t r D δ : ℝ} {v w : Velocity}


/-- A single Gaussian majorant for all finite evolutions starting from `f`. -/
def UpperEstimate (f : Velocity → ℝ) (E C a : ℝ) : Prop :=
  ∀ T C' a' u, Strip u T C' a' E → u 0 = f →
    ∀ t ∈ Icc 0 T, ∀ v, u t v ≤ bell C a v

theorem UpperEstimate.finite (he : UpperEstimate f E C a)
    (hC : 0 < C) (ha : 0 < a) (hf : TwoGaussians f c' C' a' A')
    (hm : Measurable f) (hk : KineticBound f E) (hT : 0 ≤ T) :
    ∃ u, u 0 = f ∧ Strip u T C a E := by
  let d := lifetime C a
  have hd : 0 < d := lifetime_pos hC.le ha
  have hh (n : ℕ) : ∃ u, u 0 = f ∧ Strip u (n*d) C a E := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      obtain ⟨u,hi,h⟩ := solve hf hm hk le_rfl (lifetime_pos hf.upper_pos.le hf.decay).le
      exact ⟨u,hi,h.rebind hC ha (he _ _ _ _ h hi)⟩
    | succ n ih =>
      obtain ⟨u,hi,h⟩ := ih
      obtain ⟨_,_,hg⟩ := h.curve
      have ht := right_mem_Icc.mpr h.time
      obtain ⟨u',hi',h'⟩ := solve (hg.bounds _ ht) (h.slice _) (h.kinetic _ ht) hd.le le_rfl
      have hj := h.splice_strip h' hi'
      have hz := (splice_left u u' h.time).trans hi
      rw [Nat.cast_succ,add_mul,one_mul]
      exact ⟨_,hz,hj.rebind hC ha (he _ _ _ _ hj hz)⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (T/d)
  obtain ⟨u,hi,h⟩ := hh n
  exact ⟨u,hi,h.restrict ⟨hT,((div_lt_iff₀ hd).mp hn).le⟩⟩

/-- Adjoin all finite strips using their pointwise agreement.
The solution is extended constantly before the initial time. -/
theorem assemble (hs : ∀ n : ℕ, ∃ u, u 0 = f ∧ Strip u n C a E) :
    ∃ u, u 0 = f ∧ ∀ T, 0 ≤ T → Strip u T C a E := by
  choose y hy hh using hs
  let u (t : ℝ) := y ⌈max t 0⌉₊ (max t 0)
  have eq (n : ℕ) (t : ℝ) (ht : max t 0 ≤ n) : u t = y n (max t 0) :=
    (hh _).unique (hh n) ((hy _).trans (hy n).symm)
      ⟨le_max_right _ _,Nat.le_ceil _⟩ ⟨le_max_right _ _,ht⟩
  have hm : Measurable (Function.uncurry u) := by
    let z (n : ℕ) (p : ℝ × Velocity) := y n (max p.1 0) p.2
    have hmz (n : ℕ) : Measurable (z n) :=
      (hh n).measurable.comp ((measurable_fst.max measurable_const).prodMk measurable_snd)
    refine measurable_of_tendsto_metrizable' atTop hmz (tendsto_pi_nhds.mpr ?_)
    intro p
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈max p.1 0⌉₊] with n hn
    exact congrFun (eq n _ (Nat.ceil_le.mp hn)) p.2
  refine ⟨u,by simp [u,hy],fun T hT => ?_⟩
  have h : T ≤ (⌈T⌉₊:ℝ) := Nat.le_ceil _
  apply ((hh _).restrict ⟨hT,h⟩).congr hm
  intro t ht
  simpa [max_eq_left ht.1] using eq ⌈T⌉₊ t (max_le (ht.2.trans h) (hT.trans h))

theorem UpperEstimate.global (he : UpperEstimate f E C a)
    (hC : 0 < C) (ha : 0 < a) (hf : TwoGaussians f c' C' a' A')
    (hm : Measurable f) (hk : KineticBound f E) :
    ∃ u, u 0 = f ∧ ∀ T, 0 ≤ T → Strip u T C a E :=
  assemble fun _ => he.finite hC ha hf hm hk (Nat.cast_nonneg _)

theorem evolution (hu : ∀ T, 0 ≤ T → Strip u T C a E) : SphereEvolution u E :=
  ⟨(hu _ le_rfl).measurable,fun t ht => (hu t ht).kinetic _ (right_mem_Icc.mpr ht),
    fun T hT => (hu T hT).solves⟩

end FengWangKac.Boltzmann.HSE
