-- trureturing-ref: 0af74ea226fea981c85ace7f359bb25456b68058
import Target
import Counts

theorem wishpool_solution : wishpool_target_prop := by
  intro m c _ _ weakLeaders weakRuns _
  exact ⟨FixedFubini.count_some weakLeaders weakRuns c,
    FixedFubini.count_all weakLeaders weakRuns c⟩
