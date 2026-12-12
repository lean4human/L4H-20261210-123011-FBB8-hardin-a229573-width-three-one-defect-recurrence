-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.KingDefects.HardinA229573

open D5.S3.StatisticalMechanics.Potts.KingDefects

private def edgeEquiv (n k : ℕ) : Hardin229573Edge n k ≃ KingGrid.Edge n k where
  toFun
    | .H i j => .H i j
    | .V i j => .V i j
    | .D i j => .D i j
    | .A i j => .A i j
  invFun
    | .H i j => .H i j
    | .V i j => .V i j
    | .D i j => .D i j
    | .A i j => .A i j
  left_inv e := by cases e <;> rfl
  right_inv e := by cases e <;> rfl

private theorem mono_equiv {n k : ℕ} (f : Fin n × Fin k → Fin 4)
    (e : Hardin229573Edge n k) :
    hardin229573Mono f e ↔ KingGrid.mono f (edgeEquiv n k e) := by
  cases e <;> rfl

private theorem defect_iff {n k : ℕ} (f : Fin n × Fin k → Fin 4) :
    hardin229573OneDefect f ↔ KingGrid.OneDefect f := by
  rw [KingGrid.oneDefect_iff]
  unfold hardin229573OneDefect
  constructor
  · rintro ⟨e, he, hu⟩
    refine ⟨edgeEquiv n k e, (mono_equiv f e).mp he, ?_⟩
    intro d hd
    obtain ⟨c, rfl⟩ := (edgeEquiv n k).surjective d
    exact congrArg (fun x => edgeEquiv n k x) (hu c ((mono_equiv f c).mpr hd))
  · rintro ⟨e, he, hu⟩
    refine ⟨(edgeEquiv n k).symm e, ?_, ?_⟩
    · apply (mono_equiv f ((edgeEquiv n k).symm e)).mpr
      simpa only [Equiv.apply_symm_apply] using he
    · intro d hd
      apply (edgeEquiv n k).injective
      rw [Equiv.apply_symm_apply]
      exact hu _ ((mono_equiv f d).mp hd)

private theorem count_eq (n k : ℕ) : hardin229573Count n k = KingGrid.T n k := by
  classical
  unfold hardin229573Count KingGrid.T
  apply congrArg Finset.card
  apply Finset.ext
  intro f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr (defect_iff f) Iff.rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n hn
  simp only [count_eq]
  exact HardinA229573.result n hn
