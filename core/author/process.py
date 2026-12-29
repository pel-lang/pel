from author.events import Events, Prefixes
from check.linked import BASE, ROOM, START, TEXT, process_layout
from verify import Rejected, digest


class Process(Events):
    statement = "process-rules"
    goal = "process"
    scope = "process"
    process = True
    coverage = "entry-to-exit-request"

    def select_program(self, data):
        try:
            self.size, self.end = process_layout(data)
        except ValueError as error:
            raise Rejected(str(error)) from error
        self.text = digest(data[START:self.end])
        self.parameters = (str(self.size), data[START:TEXT])

    def placement(self, result, data, image):
        if result["program"]["at"] != TEXT or self.end != TEXT + len(image) or data[TEXT:self.end] != image:
            raise Rejected("the selected function must cover the entire body after the Linux entry")
        result.update(
            program_status=self.coverage,
            entry=dict(address=BASE + START, body=BASE + TEXT, bytes=self.end - START, text=self.text,
                       room=ROOM, size=self.size, exit_group=BASE + START + 20),
        )

    def verify_execution(self, report, source, image, linked, bundle, checking):
        receipt = super().verify_execution(report, source, image, linked, bundle, checking)
        if receipt.get("Text") != self.text or receipt.get("Room") != self.size:
            raise Rejected("the receipt differs from the selected entry or initial room")
        return receipt


class ProcessPrefixes(Process):
    statement = "prefix-process-rules"
    goal = "prefix-process"
    scope = "process-prefixes"
    progress = Prefixes.progress
    history = Prefixes.history
    coverage = "entry-request-prefixes"
